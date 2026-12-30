/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Products.Basic
public import CatLib.LinearAlgebra.PureTensor
public import CatLib.CategoryTheory.Linear.Tmul
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section
/-! # Functors of two variables that are isomorphisms on tensor products of morphism spaces -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w u₁ u₂ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Category* C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category* D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category* E] [Preadditive E] [Linear k E]

/-- If `f ⊗ g ↦ T (f, g)` is an isomorphism on the tensor product of two morphism spaces,
then `T (f, g)` vanishes exactly when `f` or `g` does. -/
theorem map_eq_zero_iff_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom f g) = 0 ↔ f = 0 ∨ g = 0 := by
  rw [← he, e.map_eq_zero_iff, tmul_eq_zero_iff]

end CatLib.TensorCategory
