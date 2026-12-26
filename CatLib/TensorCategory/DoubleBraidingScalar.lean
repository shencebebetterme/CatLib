/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure
/-
Double braidings that are scalar multiples of the identity.
-/
public import CatLib.TensorCategory.FusionRules.Laws
public import CatLib.TensorCategory.MugerCenterSimple
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
/-! # Scalar double braidings -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

universe w v u t

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

omit [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The double braiding is natural in its second argument. -/
theorem braiding_comp_naturality_right (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ (β_ X Y').hom ≫ (β_ Y' X).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ X ◁ f := by
  simpa only [doubleBraiding, Iso.trans_hom, Category.assoc] using
    (CatLib.doubleBraiding_naturality_right X f).symm

/-- If the double braidings of `X` with `Y₁` and with `Y₂` are the scalars `a` and `b`, the
double braiding of `X` with `Y₁ ⊗ Y₂` is the scalar `a * b`. -/
theorem doubleBraiding_tensor_right_of_smul {X Y₁ Y₂ : C} {a b : k}
    (h₁ : (β_ X Y₁).hom ≫ (β_ Y₁ X).hom = a • 𝟙 (X ⊗ Y₁))
    (h₂ : (β_ X Y₂).hom ≫ (β_ Y₂ X).hom = b • 𝟙 (X ⊗ Y₂)) :
    (β_ X (Y₁ ⊗ Y₂)).hom ≫ (β_ (Y₁ ⊗ Y₂) X).hom = (a * b) • 𝟙 (X ⊗ (Y₁ ⊗ Y₂)) := by
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, h₂]
  simp only [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h₁]
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, smul_smul, mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- If the double braiding of `X` with `Y` is the scalar `a`, so is the double braiding of
`X` with a retract of `Y`. -/
theorem doubleBraiding_of_retract_of_smul {X Y Y' : C} {a : k} (r : Retract Y' Y)
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = a • 𝟙 (X ⊗ Y)) :
    (β_ X Y').hom ≫ (β_ Y' X).hom = a • 𝟙 (X ⊗ Y') := by
  have h1 : (β_ X Y').hom ≫ (β_ Y' X).hom =
      (β_ X Y').hom ≫ (β_ Y' X).hom ≫ X ◁ (r.i ≫ r.r) := by
    rw [r.retract]
    simp
  rw [h1, whiskerLeft_comp, ← Category.assoc, ← Category.assoc, Category.assoc (β_ X Y').hom,
    ← braiding_comp_naturality_right, Category.assoc, Category.assoc, reassoc_of% h]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← whiskerLeft_comp, r.retract,
    whiskerLeft_id]

end Scalar

end CatLib.TensorCategory
