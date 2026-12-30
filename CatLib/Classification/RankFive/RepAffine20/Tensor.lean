/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:05:00 +08:00
-/
module

public import CatLib.TensorCategory.Functor.Equivalence.Braidability
public import CatLib.Classification.RankFive.RepAffine20.Classes
public import CatLib.Classification.RankFive.NearGroupTwenty.Descent
public import CatLib.FusionCategory.Grading.PrimeSymmetry
public import CatLib.FusionCategory.Grading.PrimeBraiding
public import CatLib.Classification.RankFive.Integral.UniqueChoices

/-! # Tensor rigidity of the affine group rule of order twenty

All four linear characters lift to the center and form a Tannakian
subcategory. De-equivariantization therefore has prime dimension five.
The single nonlinear simple forces an element of the acting group
whose square moves a line. This kills the associator class of the
pointed quotient and recovers a symmetry before group recognition.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepAffine20
open CategoryTheory MonoidalCategory FusionTable FusionCenter TensorCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

local notation "R" => IntegralRule.repAffine20

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

theorem symmetry_and_uniqueness :
    Nonempty (SymmetricCategory C) ∧ Subsingleton (BraidedCategory C) := by
  let := Fintype.ofEquiv (Fin 5) e
  have m : NearGroupTwenty.IsRule (categoryTable ℂ e) := Or.inr h
  obtain ⟨H,g,f,card,pt,J,br,add,lin,full,faith⟩ := NearGroupTwenty.central_group m
  have dim : fusionGlobalFPDim (C := C) ℂ = (Nat.card H : ℝ) * (5 : ℕ) := by
    rw [NearGroupTwenty.total m,card]
    norm_num
  refine ⟨Deequivariantization.symmetric_of_prime_quotient (by decide : Nat.Prime 5) dim
    (by rw [NearGroupTwenty.unitOrder m]; decide)
    (by rw [NearGroupTwenty.rank e,NearGroupTwenty.unitOrder m]; decide) J,?_⟩
  exact Deequivariantization.braiding_unique_of_prime_quotient support h
    (by decide : Nat.Prime 5) (by decide) dim pt J (fun X Y => symmetric h X Y)

theorem admits_symmetry : Nonempty (SymmetricCategory C) := (symmetry_and_uniqueness h).1

/-- Both choices are unique on the specified tensor category itself. -/
theorem unique_choices :
    Nonempty (Unique (BraidedCategory C)) ∧ Nonempty (Unique (RibbonChoices C)) :=
  (R).unique_choices h support ((admits_symmetry h).map fun s => s.toBraidedCategory)
    (symmetry_and_uniqueness h).2

/-- Every tensor realization, with no specified braiding or pivotal
structure, is equivalent to the ordinary representation category. -/
theorem tensor_normal_form : IsTensorEquivalent ℂ C (FDRep ℂ (R).group) :=
  IsTensorEquivalent.of_braided_normal_form ((admits_symmetry h).map fun s => s.toBraidedCategory)
    (braided_normal_form h)

end CatLib.RankFive.RepAffine20
