/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:31:57 +08:00
-/
import integrations.gln.RelativeTrace

/-! # The trace on vertical invariants -/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open GenericPurity
open Module Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 45000
open PushforwardCocycleRestriction PushforwardTraceFormula
variable {B : Type} [CommRing B] [IsDomain B]
    {G U : Type} [Group G] [Group U] [TopologicalSpace G] [TopologicalSpace U]
local notation "Γ" => FractionFieldGaloisGroup B
variable {V k : Type} [Field k] [Finite k] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "E₀" => PadicAlgCl ℓ
local notation "I₀" => Fin (finrank ℂ V)

namespace RowMap

variable {H : Subgroup (FractionFieldGaloisGroup B)} {J : Set (FractionFieldGaloisGroup B)}
    {i : G →* U} (F : RowMap H J i)
    {ρ : Representation ℂ U V} (c : PlaceContinuous κ.toRingHom ρ)

local notation "β₀" => External.Companion.pull ρ i
local notation "Z₀" => adicCocycles κ.toRingHom (External.Companion.pull ρ i)

theorem mem_iff (v : V) :
    vectorPlace V κ v ∈ (F.system c).cofix H ↔ v ∈ (β₀).invariants := by
  rw [mem_cofix]
  constructor
  · intro h x
    obtain ⟨g,rfl⟩ := F.surj x
    apply (vectorPlace V κ).injective
    change vectorPlace V κ (ρ (i (F.s g)) v) = _
    rw [← F.acts c g]
    exact h _ (H.inv_mem g.property)
  intro hv g hg
  let y : H := ⟨g,hg⟩
  have e := F.acts c y⁻¹ v
  rw [Subgroup.coe_inv,inv_inv,show ρ (i (F.s y⁻¹)) v = v from hv _] at e
  exact e

def fixedMap : (β₀).invariants →ₛₗ[(κ : ℂ →+* E₀)] (F.system c).cofix H where
  toFun := fun v => ⟨vectorPlace V κ v.val,(F.mem_iff c v).mpr v.property⟩
  map_add' a b := Subtype.ext (map_add (vectorPlace V κ) a.val b.val)
  map_smul' a b := Subtype.ext (map_smulₛₗ (vectorPlace V κ) a b.val)

def fixed : (β₀).invariants ≃ₛₗ[(κ : ℂ →+* E₀)] (F.system c).cofix H := by
  apply LinearEquiv.ofBijective (F.fixedMap c)
  constructor
  · intro v w h
    exact Subtype.ext ((vectorPlace V κ).injective (congrArg Subtype.val h))
  rintro ⟨x,hx⟩
  obtain ⟨v,rfl⟩ := (vectorPlace V κ).surjective x
  exact ⟨⟨v,(F.mem_iff c v).mp hx⟩,rfl⟩

variable [CompactSpace G] [T2Space U] [IsTopologicalGroup U]
    (N : NormalInclusion i)

theorem fixed_trace (g : Γ) :
    trC ((F.system c).cofix H) (M (F.system c) g⁻¹) =
      κ (character (N.coefficients ρ).h0 (F.t g)) := by
  have e (v : V) : vectorPlace V κ v ᵥ* M (F.system c) g⁻¹ =
      vectorPlace V κ (ρ (F.t g) v) := row_action (ρ := pull ρ F.t) (κ := κ) (c.comp F.cont) g v
  have m : ∀ v ∈ (F.system c).cofix H, v ᵥ* M (F.system c) g⁻¹ ∈ (F.system c).cofix H := by
    intro v hv
    obtain ⟨v,rfl⟩ := (vectorPlace V κ).surjective v
    rw [e,F.mem_iff c]
    exact ((N.coefficients ρ).h0 (F.t g) ⟨v,(F.mem_iff c v).mp hv⟩).property
  rw [trC,dite_eq_left m]
  exact trace_semilinear (V := (β₀).invariants) (W := (F.system c).cofix H)
    κ (F.fixed c) ((N.coefficients ρ).h0 (F.t g)) _ (fun x => Subtype.ext (e x.val).symm)

end RowMap
end Relative
end CatLib.Frobenius.Gln
