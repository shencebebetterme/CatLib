/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Linearity on pairs of arrows detected on a single pair of Hom modules -/

@[expose] public section
open CategoryTheory
open scoped TensorProduct
namespace CatLib.TensorCategory

variable {k : Type*} [CommRing k]
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear k C] [Linear k D] [Linear k E]

/-- A functor of two variables that factors through a linear map on the tensor product of
morphism spaces is additive in its first variable. -/
theorem map_add_left_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (f f' : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (f + f') g) = T.map (Prod.mkHom f g) + T.map (Prod.mkHom f' g) := by
  rw [← he, ← he, ← he, TensorProduct.add_tmul, map_add]

/-- A functor of two variables that factors through a linear map on the tensor product of
morphism spaces is additive in its second variable. -/
theorem map_add_right_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (f : X ⟶ X') (g g' : Y ⟶ Y') :
    T.map (Prod.mkHom f (g + g')) = T.map (Prod.mkHom f g) + T.map (Prod.mkHom f g') := by
  rw [← he, ← he, ← he, TensorProduct.tmul_add, map_add]

/-- A functor of two variables that factors through a linear map on the tensor product of
morphism spaces commutes with scalars in its first variable. -/
theorem map_smul_left_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (a • f) g) = a • T.map (Prod.mkHom f g) := by
  rw [← he, ← he, ← TensorProduct.smul_tmul', map_smul]

/-- A functor of two variables that factors through a linear map on the tensor product of
morphism spaces commutes with scalars in its second variable. -/
theorem map_smul_right_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom f (a • g)) = a • T.map (Prod.mkHom f g) := by
  rw [← he, ← he, TensorProduct.tmul_smul, map_smul]

end CatLib.TensorCategory
