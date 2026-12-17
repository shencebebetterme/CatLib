/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:32:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Strictification of a braided monoidal category

The word construction keeps its original strict tensor. The crossing on words
is the crossing on their evaluations conjugated by the append comparisons.
See Joyal–Street, *Braided tensor categories*, §2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Strictification
open CategoryTheory CategoryTheory.MonoidalCategory Functor.Monoidal
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

instance wordBraiding : BraidedCategory (Words C) :=
  BraidedCategory.ofFullyFaithful (evaluation C)

/-- Evaluation of the crossing of words `x,y` uses the inverse comparison
for `x ++ y` and the forward comparison for `y ++ x`. -/
theorem evaluation_braiding (x y : Words C) :
    (evaluation C).map (β_ x y).hom =
      (appendIso x y).inv ≫ (β_ (eval x) (eval y)).hom ≫ (appendIso y x).hom := by
  let e := (appendIso x y).symm ≪≫ β_ (eval x) (eval y) ≪≫ appendIso y x
  exact (evaluation C).map_preimage e.hom

instance evaluationBraided : (evaluation C).Braided where
  braided x y := by
    rw [evaluation_braiding]
    change (appendIso x y).hom ≫ (appendIso x y).inv ≫ _ = _ ≫ (appendIso y x).hom
    rw [Iso.hom_inv_id_assoc]
    rfl

instance strictMonoidalEquivalence_braided : (strictMonoidalEquivalence C).functor.Braided :=
  inferInstanceAs (evaluation C).Braided

instance strictMonoidalEquivalence_inverse_braided :
    (strictMonoidalEquivalence C).inverse.Braided :=
  inverseBraided (strictMonoidalEquivalence C)

end CatLib.Strictification
