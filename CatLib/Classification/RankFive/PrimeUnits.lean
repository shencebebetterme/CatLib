/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:40:49 +08:00
-/
module

public import CatLib.Classification.RankFive.IntegralSubcategory
public import CatLib.FusionCategory.Grading.SmallOrbits
public import CatLib.FusionCategory.Grading.TambaraYamagamiUnits
public import CatLib.FusionCategory.NearIntegral.Divisibility

/-! # The actions of three and four invertibles at rank five

For a group of order three, orbit sizes already force the two other
simples to be fixed. For a group of order four, the complement is
a singleton. In that case weak integrality suffices for integrality.

See S. Palcoux, hexagon 2611.00986v3, §7, pp. 14–15.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5)
local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C
local notation "u" => fusionUnitClass (C := C) ℂ

theorem pointed_order : Fintype.card (P).Label = Nat.card (Skeleton C)ˣ := by
  rw [← Nat.card_congr (invertibleLabelsEquiv ℂ (C := C)),Nat.card_eq_fintype_card]

include rank

theorem fixed_three (unitOrder : Nat.card (Skeleton C)ˣ = 3) :
    ∀ i : I, ¬ IsTensorInvertible i.rep → (P) ≤ leftStabilizer ℂ i.rep :=
  fixes_of_small_complement Nat.prime_three
    ((HasTambaraYamagamiRules.pointed_dimension ℂ).trans (by rw [unitOrder])) (by omega)

theorem four_mass {x : I} (mem : ∀ i, i ≠ x → fusionFPDim ℂ i.rep = 1) :
    ∑ i ∈ Finset.univ.erase x, fusionFPDim ℂ i.rep ^ 2 = 4 := by
  have one : ∀ i ∈ Finset.univ.erase x, fusionFPDim ℂ i.rep ^ 2 = 1 :=
    fun i hi => by rw [mem i (Finset.mem_erase.mp hi).1,one_pow]
  rw [Finset.sum_congr rfl one]
  simp [Finset.card_erase_of_mem,rank]

theorem integral_of_weak_four (unitOrder : Nat.card (Skeleton C)ˣ = 4)
    (wi : IsWeaklyIntegralFusion (C := C) ℂ) : IsIntegralFusion (C := C) ℂ := by
  obtain ⟨x,mem⟩ := near_of_four rank (P) (pointed_order.trans unitOrder)
  have near : IsNearIntegralAt ℂ x := ⟨_,mem⟩
  apply near.integral_of_weak wi
  intro zero
  have dim : fusionFPDim ℂ x.rep ^ 2 = 4 := by
    rw [near.quadratic,zero,Nat.cast_zero,zero_mul,zero_add]
    exact four_mass rank (fun i hi => fusionFPDim_rep_of_invertible ℂ i ((mem i).mpr hi))
  exact ⟨2, by push_cast; nlinarith [fusionFPDim_rep_pos ℂ x]⟩

end CatLib.RankFive
