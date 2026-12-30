/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:13:47 +08:00
-/
module

import CatLib.Classification.RankFive.RepFrobenius21.Rigidity

/-! # Tensor, braided and ribbon recognition for the order-twenty-one table -/

noncomputable section
open CatLib CatLib.RankFive CatLib.RankFive.RepFrobenius21
open CategoryTheory FusionTable TensorCategory
universe u v

local notation "R" => IntegralRule.repFrobenius21
local notation "laws" => table_laws Model.repFrobenius21

-- No braiding, pivotal structure or integrality is supplied.
example {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    (rank : Nat.card (SimpleClass C) = 5)
    (dim : fusionGlobalFPDim (C := C) ℂ = 21) :
    IsTensorEquivalent ℂ C (FDRep ℂ (R).group) :=
  tensor_iff_rank_dimension.mpr ⟨rank,dim⟩

example {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table .repFrobenius21) :
    Nonempty (SymmetricCategory C) ∧ IsTensorEquivalent ℂ C (FDRep ℂ (R).group) :=
  ⟨admits_symmetry h,tensor_normal_form h⟩

-- Uniqueness on a fixed carrier is stronger than the cardinality of a quotient.
example {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table .repFrobenius21) :
    Nonempty (Unique (BraidedCategory C)) ∧ Nonempty (Unique (RibbonChoices C)) :=
  unique_choices h

example {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [BraidedCategory C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table .repFrobenius21)
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
    (r : RibbonStructure C) (s : RibbonStructure D)
    (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful] :
    (∀ X Y, PreservesCrossing F X Y) ∧
      ∀ X, F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X) :=
  ⟨preserves_crossing h F, preserves_twist h r s F⟩

example :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ laws)) = 1 ∧
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{u,v} ℂ laws)) = 1 ∧
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{u,v} ℂ laws)) = 1 ∧
    Function.Bijective (BraidedRealization.forgetBraiding.{u,v} ℂ laws) ∧
    Function.Bijective (RibbonRealization.forgetRibbon.{u,v} ℂ laws) :=
  ⟨card_tensor,card_braided,card_ribbon,forgetBraiding_bijective,forgetRibbon_bijective⟩

example (P : Realization.{u,v} ℂ laws) :
    Nat.card (Quotient P.braidingSetoid) = 1 ∧
    Nat.card (Quotient P.ribbonChoiceSetoid) = 1 :=
  ⟨card_braidings P,card_ribbon_choices P⟩

#print axioms CatLib.IsAssociatorCocycle.trivial_of_moved_square
#print axioms CatLib.CategoricalGroupAction.cyclic_symmetric
#print axioms CatLib.FusionTable.DiagonalSupport.central_tannakian_of_prime
#print axioms CatLib.RankFive.RepFrobenius21.tensor_iff_rank_dimension
#print axioms CatLib.RankFive.RepFrobenius21.forgetBraiding_bijective
#print axioms CatLib.RankFive.RepFrobenius21.card_ribbon_choices
#print axioms CatLib.RankFive.RepFrobenius21.unique_choices
#print axioms CatLib.RankFive.RepFrobenius21.preserves_twist
