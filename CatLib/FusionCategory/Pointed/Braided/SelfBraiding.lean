/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.GroupTheory.AbelianThreeCocycle.Basic
public import CatLib.TensorCategory.DoubleBraidingScalar
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.InvertibleSimple
public import CatLib.TensorCategory.SimpleGroup.Laws
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

@[expose] public section
/-! # The self-braiding scalars of a pointed braided fusion category -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

universe t w v u

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- If the self-braidings of `X` and `Y` and the double braiding of `Y` with `X` are scalars,
the self-braiding of `X ⊗ Y` is the product of the three. -/
theorem braiding_tensor_self_of_smul {X Y : C} {a d m : k}
    (ha : (β_ X X).hom = a • 𝟙 (X ⊗ X)) (hd : (β_ Y Y).hom = d • 𝟙 (Y ⊗ Y))
    (hm : (β_ Y X).hom ≫ (β_ X Y).hom = m • 𝟙 (Y ⊗ X)) :
    (β_ (X ⊗ Y) (X ⊗ Y)).hom = (a * d * m) • 𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) := by
  have key : (β_ (X ⊗ Y) (X ⊗ Y)).hom = (a * d) •
      ((α_ X Y (X ⊗ Y)).hom ≫ X ◁ (α_ Y X Y).inv ≫
        X ◁ (((β_ Y X).hom ≫ (β_ X Y).hom) ▷ Y) ≫ X ◁ (α_ Y X Y).hom ≫
          (α_ X Y (X ⊗ Y)).inv) := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom, ha, hd]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      whiskerLeft_comp, comp_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
    congr 1
    monoidal
  rw [key, hm, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul]
  congr 1
  monoidal

end Scalar

end CatLib.TensorCategory
