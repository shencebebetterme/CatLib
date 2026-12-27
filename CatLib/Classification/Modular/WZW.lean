/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 19:22:30 +08:00
-/
module

public import CatLib.Classification.Modular.PrimeModel
public import CatLib.Models.SlTwo.Prime
public import CatLib.Models.SlTwo.PropertyF
public import CatLib.Models.WZW.CyclicRules
public import CatLib.Models.WZW.EvenOrthogonalEight.LevelOne
public import CatLib.Models.WZW.SpecialLinearThree.Adjoint

@[expose] public section

/-! # WZW representatives of the twelve prime rules

The models use the recoupling categories at type A₁, their integral
subcategories, the level-one cyclic categories, the D₄ level-one alcove
and the integral subcategory of the A₂ level-four alcove.
-/

noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

namespace PrimeModularRule
open SlTwo WZW.ALevelOne

local instance (k : ℕ) : BraidedFusionCategory ℂ (SU2.EvenPart k) :=
  BraidedFusionCategory.ofExisting ℂ (SU2.EvenPart k)
local instance : BraidedFusionCategory ℂ WZW.SpecialLinearThree.Integral :=
  BraidedFusionCategory.ofExisting ℂ WZW.SpecialLinearThree.Integral

/-- A concrete prime modular category and a based-ring identification
for each entry. The ribbon on every integral sector is restricted from
the full model. -/
def model : (a : PrimeModularRule) → Model a
  | .fibonacci => .ofRule _ (SU2.even_prime_of_prime_rank 3 (by decide) (by decide))
      (fibonacci_labels.trans (SU2.integral_rule 1))
  | .cyclicTwo => .ofRule _ (SU2.prime_of_succ_prime 1 (by decide))
      ((show FusionTable.Relabels (entry .cyclicTwo).table (table 1) from
        ⟨Equiv.refl _, by decide +kernel⟩).trans (SU2.fusion_rule 1))
  | .cyclicThree => .ofRule _ (prime_of_succ_prime 2 (by decide))
      (cyclicThree_labels.trans (cyclic_rule 2))
  | .ising => .ofRule _ (SU2.prime_of_succ_prime 2 (by decide))
      (ising_labels.trans (SU2.fusion_rule 2))
  | .adjointFive => .ofRule _ (SU2.even_prime_of_prime_rank 5 (by decide) (by decide))
      (adjointFive_labels.trans (SU2.integral_rule 2))
  | .cyclicFour => .ofRule _ prime_three (cyclicFour_labels.trans (cyclic_rule 3))
  | .kleinFour => .ofRule _ WZW.EvenOrthogonalEight.levelOne.1
      WZW.EvenOrthogonalEight.levelOne.2.2.symm
  | .adjointSeven => .ofRule _ SU2.even_prime_seven
      (adjointSeven_labels.trans (SU2.integral_rule 3))
  | .cyclicFive => .ofRule _ (prime_of_succ_prime 4 (by decide))
      (cyclicFive_labels.trans (cyclic_rule 4))
  | .suTwoFour => .ofRule _ (SU2.prime_of_succ_prime 4 (by decide))
      (suTwoFour_labels.trans (SU2.fusion_rule 4))
  | .adjointNine => .ofRule _ (SU2.even_prime_of_prime_rank 9 (by decide) (by decide))
      (adjointNine_labels.trans (SU2.integral_rule 4))
  | .adjointThreeFour => .ofRule _ WZW.SpecialLinearThree.integral_prime
      ⟨WZW.SpecialLinearThree.integralLabels,fun i j k =>
        congrFun (congrFun (congrFun WZW.SpecialLinearThree.integral_table.symm i) j) k⟩

/-- The five pointed WZW representatives in the list. -/
theorem model_pointed (a : PrimeModularRule)
    (ha : a = .cyclicTwo ∨ a = .cyclicThree ∨ a = .cyclicFour ∨ a = .kleinFour ∨
      a = .cyclicFive) : IsPointedTensorCategory (C := a.model.C) := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact SU2.level_one_pointed
  · exact pointed 2
  · exact pointed 3
  · exact WZW.EvenOrthogonalEight.levelOne.2.1
  · exact pointed 4

/-- The level-two and level-four full SU(2) categories have integral
global Frobenius–Perron dimension. -/
theorem model_weaklyIntegral (a : PrimeModularRule) (ha : a = .ising ∨ a = .suTwoFour) :
    IsWeaklyIntegralFusion (C := a.model.C) ℂ := by
  rcases ha with rfl | rfl
  · exact (SlTwo.weaklyIntegral_iff ℂ (SU2.labels 2) (SU2.data 2).categoryTable_eq).mpr (by decide)
  · exact (SlTwo.weaklyIntegral_iff ℂ (SU2.labels 4) (SU2.data 4).categoryTable_eq).mpr (by decide)

end PrimeModularRule

/-- Every prime modular category of rank two through five is
Grothendieck equivalent to exactly one WZW representative. -/
theorem RibbonStructure.IsPrimeModular.wzw_classification {C : Type*} [Category* C]
    [BraidedFusionCategory ℂ C] {r : RibbonStructure C} (h : r.IsPrimeModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : PrimeModularRule, Nonempty (FusionRulesEquiv ℂ C a.model.C) := by
  simpa only [PrimeModularRule.Model.equivalent_iff] using h.grothendieck_ring_classification lo hi

end CatLib
