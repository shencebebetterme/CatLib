/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.CategoryTheory.TensorInverse
public import Canon.Lemmas.Pivotal.Linear
public import Canon.Lemmas.Pivotal.Twist
public import Canon.Lemmas.TensorCat.CentralizerFunctor
public import Canon.Lemmas.TensorCat.Equivalence.Tensor
public import Canon.Lemmas.TensorCat.SimpleClassDual
public import Canon.ModularExtension.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.FinGroupCharZero

@[expose] public section
/-! # Modular extensions: first consequences -/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

section SuperModular

/-- An object of a braided linear category isomorphic to one with self-braiding `-𝟙` has
self-braiding `-𝟙`. -/
theorem braiding_self_eq_neg_id_of_iso {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] {X Y : C} (e : X ≅ Y)
    (h : (β_ Y Y).hom = -𝟙 _) : (β_ X X).hom = -𝟙 _ := by
  have h1 : (β_ X X).hom = (e.hom ⊗ₘ e.hom) ≫ (β_ Y Y).hom ≫ (e.inv ⊗ₘ e.inv) := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, e.hom_inv_id,
      tensorHom_id, id_whiskerRight, Category.comp_id]
  rw [h1, h, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
    tensorHom_comp_tensorHom, e.hom_inv_id, tensorHom_id, id_whiskerRight]

end SuperModular

end TensorCat
