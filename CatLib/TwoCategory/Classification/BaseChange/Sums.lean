/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Biproducts.Retracts
/-
Direct sums of the 1-morphisms of a base change.
-/
public import CatLib.TwoCategory.Classification.BaseChange.HomObject

@[expose] public section
open CatLib
/-!
# Direct sums in a base change

The 1-morphisms between values of a base change are retracts of multiples of values.  If idempotents
split, they have direct sums, because the values and their multiples have them.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.IsBaseChange.hasFiniteBiproducts`: the 1-morphisms
  between values of a base change of a multifusion 2-category have direct sums if idempotents split.
-/

universe v u

open CategoryTheory Bicategory CatLib.TwoCategory CatLib.TensorCategory Limits

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (t : SuperFiberFunctor k E)
  {X : CentralCat.{u, u} k (Fin 1) E} {Y : CentralCat.{u, u} k (Fin 1) (VecG.superVec k)}

/-- The 1-morphisms between values of a base change of a multifusion 2-category to super vector
spaces have direct sums if their idempotents split. -/
theorem IsBaseChange.hasFiniteBiproducts (hX : X.toGrayCat.IsMultifusion)
    {Φ : X ⟶ restricted t.functor Y} (hΦ : IsBaseChange Φ) (x y : X.toGrayCat.hom 0 0)
    (h : IsIdempotentComplete
      ((Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ Φ.functor.obj 0 0 y)) :
    HasFiniteBiproducts
      ((Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ Φ.functor.obj 0 0 y) := by
  have := (hX.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1.toHasFiniteBiproducts
  have : HasFiniteBiproducts (VecG.superVec k) := AdmitsLocallyFinite.hasFiniteBiproducts k _
  refine hasFiniteBiproducts_of_orthogonal fun n g => ?_
  choose f s r using fun j => hΦ.exists_retract (g j)
  let F := (Φ.functor.fn 0 0).map x y
  let J := centralAct Y (Φ.functor.obj 0 0 y)
  refine ⟨F.obj (⨁ f) ≫ J.obj (⨁ s),
    fun j => (r j).some.i ≫ F.map (biproduct.ι f j) ▷ _ ≫ _ ◁ J.map (biproduct.ι s j),
    fun j => _ ◁ J.map (biproduct.π s j) ≫ F.map (biproduct.π f j) ▷ _ ≫ (r j).some.r,
    fun j => ?_, fun j j' hj => ?_⟩
  · have h₁ : J.map (biproduct.ι s j) ≫ J.map (biproduct.π s j) = 𝟙 _ := by
      rw [← J.map_comp, biproduct.ι_π_self, J.map_id]
    have h₂ : F.map (biproduct.ι f j) ≫ F.map (biproduct.π f j) = 𝟙 _ := by
      rw [← F.map_comp, biproduct.ι_π_self, F.map_id]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, h₁, whiskerLeft_id, Category.id_comp,
      ← comp_whiskerRight_assoc, h₂, id_whiskerRight, Category.id_comp, (r j).some.retract]
  · have h₁ : J.map (biproduct.ι s j) ≫ J.map (biproduct.π s j') = 0 := by
      rw [← J.map_comp, biproduct.ι_π_ne _ hj, J.map_zero]
    have h₀ := CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul (k := k) (F.obj (⨁ f)) (0 : k)
      (0 : J.obj (s j) ⟶ J.obj (s j'))
    rw [zero_smul, zero_smul] at h₀
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, h₁, h₀, zero_comp, comp_zero, comp_zero]

end CatLib.HigherCategory.MultifusionClassification
