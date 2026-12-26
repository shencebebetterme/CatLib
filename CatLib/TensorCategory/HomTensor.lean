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
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section
/-! # Functors of two variables that are isomorphisms on tensor products of morphism spaces -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u₁ u₂ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- A pure tensor of two non-zero vectors over a field is non-zero. -/
theorem tmul_ne_zero_of_ne_zero {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[k] y ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hx
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k hy
  intro h0
  have h1 := congrArg (fun t => TensorProduct.lid k k (TensorProduct.map φ ψ t)) h0
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_zero, smul_eq_mul] at h1
  exact mul_ne_zero hφ hψ h1

/-- A pure tensor over a field vanishes exactly when one of its factors does. -/
theorem tmul_eq_zero_iff {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (x : V) (y : W) :
    x ⊗ₜ[k] y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact tmul_ne_zero_of_ne_zero (fun hx => hne (Or.inl hx)) (fun hy => hne (Or.inr hy)) h0
  · rintro (rfl | rfl)
    · exact TensorProduct.zero_tmul _ _
    · exact TensorProduct.tmul_zero _ _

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

/-- If `f ⊗ g ↦ T (f, g)` is an isomorphism on the tensor product of two morphism spaces,
then `T (f, g)` vanishes exactly when `f` or `g` does. -/
theorem map_eq_zero_iff_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom f g) = 0 ↔ f = 0 ∨ g = 0 := by
  rw [← he, e.map_eq_zero_iff, tmul_eq_zero_iff]

end CatLib.TensorCategory
