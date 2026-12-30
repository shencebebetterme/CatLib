/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:04:55 +08:00
-/
import integrations.gln.RamifiedFrobenius
import integrations.gln.CurveTower
import CatLib.FusionCategory.Frobenius.TangentCongruence

/-! # Extra tests at the punctures of a vertical curve

All lifts of all Frobenius elements at missing points can be used
as tests. Agreement, purity and the unit condition hold at these
points, and their traces lie in the closure of the good traces.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands Module Set Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open scoped Classical

variable {p ℓ : ℕ} {P : ProfiniteGrp.{0}} {U : Set P}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

namespace Presentation

variable (C : Presentation (P := P) U p ℓ)

def allTests : Set P :=
  {z | ∃ v, ∃ g ∈ (places C.field.k C.field.K).frobenius v,
    ∃ n : ℕ, 0 < n ∧ C.field.map (g^n) = z}

theorem subset : U ⊆ C.allTests := by
  intro z hz
  obtain ⟨_,⟨v,_,g,hg,n,hn,rfl⟩,rfl⟩ := C.exhaustive hz
  exact ⟨v,g,hg,n,hn,rfl⟩

def bounded {J : Type} [Group J] (j : P →* J) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ v, ∀ g ∈ (places C.field.k C.field.K).inertia v,
    j (C.field.map (g^r)) = 1

variable [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ P V} {S : Set (PadicAlgCl ℓ)}

theorem at_punctures (th : CurveTheorems) (c : PlaceContinuous κ.toRingHom ρ)
    (cl : IsClosed S) (a : ∀ x ∈ U, Controlled ι.toRingHom S ρ x)
    {r : ℕ} (pos : 0 < r) (kill : ∀ v, ∀ g ∈ (places C.field.k C.field.K).inertia v,
      ρ (C.field.map (g^r)) = 1) :
    ∃ τ : Representation ℂ P V, PlaceContinuous ι.toRingHom τ ∧
      (∀ t, ι (character τ t) ∈ S) ∧ ∀ z ∈ C.allTests,
        character τ z = character ρ z ∧ Controlled ι.toRingHom S ρ z := by
  let L := C.field
  let F := pull ρ L.map
  have k : PlaceContinuous κ.toRingHom F := c.comp L.cont
  have un : ∀ v ∉ L.omitPlaces, ∀ g ∈ (places L.k L.K).inertia v, F g = 1 := by
    intro v hv g hg
    change ρ (L.map g) = _
    rw [L.unramified v hv g hg,map_one]
  obtain ⟨_,v,hv,g,hg,_⟩ := L.dense.nonempty
  obtain ⟨π,cp,j⟩ := good_companion th.langlands th.tensor L.global L.hp L.hl k L.few un hg
    (ι := ι) (a _ (L.images v hv g hg)).unit
  have pure : ∀ v ∉ L.omitPlaces, ∀ g ∈ (places L.k L.K).frobenius v, PureAt F g :=
    fun v hv g hg => (a _ (L.images v hv g hg)).pure
  have eq := fun v hv => (j v (un v hv)).2
  obtain ⟨τ,ct,e⟩ := InertiaPresentation.factor (P := P) (C := L) (σ := ρ)
    (κ := κ) (ι := ι) th.factors C.generated c cp (fun x hx => (a x hx).pure)
    (fun v hv => (j v (un v hv)).1) eq
  have all (z) (hz : z ∈ C.allTests) :
      (ρ z).charpoly = (τ z).charpoly ∧ PureAt ρ z := by
    obtain ⟨v,g,hg,n,hn,rfl⟩ := hz
    obtain ⟨poly,p⟩ := ramified_frobenius th.langlands th.tensor L.global L.hp L.hl
      k cp L.few eq pure pos kill hg
    refine ⟨?_,p.pow hn⟩
    change (F (g^n)).charpoly = (τ (L.map _)).charpoly
    rw [e,map_pow,map_pow]
    apply charpoly_of_powers
    intro a
    rw [← pow_mul,← pow_mul]
    exact powers_of_charpoly poly _
  have mem (t : P) : ι (character τ t) ∈ S := by
    have cont : Continuous (fun z => ι (character τ z)) := ct (LinearMap.trace ℂ V)
    apply closure_minimal _ (cl.preimage cont) (C.dense t)
    intro z hz
    change ι (character τ z) ∈ S
    rw [← character_of_charpoly (all z (C.subset hz)).1]
    exact (a z hz).trace
  exact ⟨τ,ct,mem,fun z hz =>
    ⟨(character_of_charpoly (all z hz).1).symm,
      Controlled.of_lift ct (all z hz).1 (all z hz).2 (mem _)⟩⟩

end Presentation

open Lean in
run_cmd do
  for name in [``Presentation.at_punctures] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
