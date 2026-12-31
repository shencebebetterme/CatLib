/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:53:56 +08:00
-/
import integrations.gln.PencilChart
import integrations.gln.OneCusp
import CatLib.FusionCategory.Frobenius.SplittingByPencils
import Lean.Util.CollectAxioms

/-! # Splitting pure braid representations via Frobenius on the word algebra -/

noncomputable section
namespace CatLib.Frobenius.Gln.Pencils
open Function Set Filter Topology PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ}

open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

open External.Companion Growth Module
variable {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {m : ProfiniteInt₃} {f : F2} {s : Operator}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A single exponent for meridians, with no bound on the whole image. -/
def Meridians (ρ : Representation ℂ (Pure n) V) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ i : ℕ, ∀ g : Pure n, IsConj (sq n i ^ 2) g.val → ρ g ^ M = 1

variable {ρ : Representation ℂ (Pure n) V}

omit [FiniteDimensional ℂ V] in
theorem Meridians.periodic (h : Meridians ρ) : Periodic ρ := by
  obtain ⟨M,hM,h⟩ := h
  refine ⟨M,hM,fun S c k g => ?_⟩
  have cl : IsClosed ((S.map (Pure n).subtype) : Set (ProfiniteBraidModFullTwist n)) :=
    (Subgroup.isClosed_topologicalClosure _).isClosedMap_subtype_val _ c
  have all : Pure n ≤ S.map (Pure n).subtype := by
    refine Subgroup.topologicalClosure_minimal (Subgroup.normalClosure
      (range fun i => sq n i ^ 2)) ?_ cl
    change Subgroup.closure (Group.conjugatesOfSet (range fun i => sq n i ^ 2)) ≤ _
    rw [Subgroup.closure_le]
    intro t ht
    obtain ⟨_,⟨i,rfl⟩,e⟩ := Group.mem_conjugatesOfSet_iff.mp ht
    have ht' : t ∈ Pure n := Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ht)
    exact ⟨⟨_,ht'⟩,k _ (h i _ e),rfl⟩
  obtain ⟨w,hw,e⟩ := all g.property
  exact (show w = g from Subtype.ext e) ▸ hw

/-- Away from finitely many residual primes the same criterion works for
all marked lifts. The exceptional primes are independent of the lift. -/
theorem splitting (c : PlaceContinuous κ.toRingHom ρ) (h : Periodic ρ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ {m f s}, IsGrothendieckTeichmullerPair m f →
      Tripod.Tested κ p m f → ∀ a : Spec m f s, ∀ u : End ℂ (imageAlgebra ρ),
        Transport ρ (a.pure n).toMonoidHom u → ρ.IsSemisimpleRepresentation := by
  obtain ⟨D,k⟩ := chart n
  filter_upwards [suitable D c] with p ap prime m f s l b a u t
  exact t.splitting c h (ap prime) (k l a) l.bij.2 b


theorem semisimple_of_transport (c : PlaceContinuous κ.toRingHom ρ)
    (h : Meridians ρ) (M : ℕ) (pos : 0 < M) {U : Set F2} (o : IsOpen U) (e : 1 ∈ U)
    (r : ∀ {m f}, IsGrothendieckTeichmullerPair m f → (∃ b, m = b^M) → f ∈ U →
      ∃ s, ∃ a : Spec m f s, ∃ u, Transport ρ (a.pure n).toMonoidHom u) :
    ρ.IsSemisimpleRepresentation := by
  obtain ⟨d,l⟩ := eventually_atTop.mp (splitting c h.periodic)
  obtain ⟨p,b,t⟩ := Nat.exists_infinite_primes (max (ℓ+1) d)
  have ne : ℓ ≠ p := by omega
  obtain ⟨m,f,k,bm,x,_,w⟩ := Tripod.near_tested (κ := κ) t ne o e M pos
  obtain ⟨s,a,u,y⟩ := r k bm x
  exact l p ((le_max_right _ _).trans b) t k w a u y

open Lean in
run_cmd do
  for name in [``Meridians.periodic, ``splitting, ``semisimple_of_transport] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Pencils
