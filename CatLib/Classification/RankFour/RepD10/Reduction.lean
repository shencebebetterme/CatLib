/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:42:00 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Action
public import CatLib.Classification.RankFour.RepD10.Central
import CatLib.FusionCategory.Grading.PrimePowerTransfer

/-! # Recovering the isometric action from any braided dihedral category

De-equivariantization by the transparent pointed part has dimension five,
hence is pointed. Every simple outside the kernel has dimension two.
The recovered action is therefore free away from the unit, and the
three marked forms exhaust all possibilities.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open CategoryTheory MonoidalCategory LowRankPointed GeneralizedDihedral
open PointedBraiding AbelianThreeCocycle Deequivariantization ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1150000

universe v u
variable {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repD10.table)
include h

theorem dims (i : SimpleClass C) (ni : ¬ IsTensorInvertible i.rep) :
    fusionFPDim ℂ i.rep = Nat.card Two := by rw [nonunit_dimension h i ni,card_two]; norm_num

omit h in
theorem quotient_pointed {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    (d : fusionGlobalFPDim (C := D) ℂ = Nat.card Five) : IsPointedTensorCategory (C := D) := by
  let := SimpleClass.fintype ℂ D
  exact FusionGrading.pointed_of_prime_globalFPDim_of_charZero ℂ
    (by rw [card_five]; decide : (Nat.card Five).Prime) d

theorem quotient_model {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    {J : C ⥤ D} [J.Braided] [J.Additive] (dom : IsDominant J) (r : Recovered ℂ Two J)
    (ker : ∀ i : SimpleClass C, IsTensorInvertible i.rep → IsSumOfTensorUnits (J.obj i.rep))
    (d : fusionGlobalFPDim (C := D) ℂ = 5) :
    ∃ t, Nonempty (LinearBraidedEquivalence ℂ D (RibbonModel (cocycle t))) ∧
      Nonempty (LinearBraidedEquivalence ℂ C (action t).Model) := by
  have dim : fusionGlobalFPDim (C := D) ℂ = Nat.card Five := by rw [card_five,d]; norm_num
  exact IsometricAction.quotient_model action (dims h) dom r ker dim (quotient_pointed dim) marks

/-- Identify simultaneously the actual quotient and the original category. -/
theorem reduction :
    ∃ (t : Fin 3) (D : Type (max u v)) (_ : Category.{v} D) (_ : BraidedFusionCategory ℂ D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear ℂ) (_ : J.Faithful),
      IsDominant J ∧ Recovered ℂ Two J ∧
      (∀ X, pointedSubcategory X → IsSumOfTensorUnits (J.obj X)) ∧
      Nonempty (LinearBraidedEquivalence ℂ D (RibbonModel (cocycle t))) ∧
      Nonempty (LinearBraidedEquivalence ℂ C (action t).Model) := by
  let := SimpleClass.fintype ℂ C
  exact IsometricAction.prime_reduction action (dims h) (by rw [card_two]; decide)
    (transparent h) (pointed_tannakian h) (by rw [pointed_mass h,card_two]; norm_num)
    (by rw [total h,card_two,card_five]; norm_num) (by intro D _ _ J _ _ dom d; exact quotient_pointed d) marks

theorem braided_model :
    ∃ t, Nonempty (LinearBraidedEquivalence ℂ C (action t).Model) := by
  obtain ⟨t,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := reduction h
  exact ⟨t,q⟩

end CatLib.RankFour.RepD10
