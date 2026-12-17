/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:25:20 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Bilinearity detected by epimorphic tensorators

When `U(X) ⊗ U(Y) ⟶ U(X ⊗ Y)` is epi, naturality tests equations
between whiskered maps in the target of a faithful functor.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Preadditive

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D]
  (U : C ⥤ D) [U.Faithful] [U.Additive] [U.LaxMonoidal] [∀ X Y, Epi (μ U X Y)]

include U in
/-- Additivity of both tensors in `D` descends to `C` via the quotient maps `μ_{X,Y}`. -/
theorem monoidalPreadditiveOfEpiTensorators : MonoidalPreadditive C where
  whiskerLeft_zero {X Y Z} := by
    apply U.map_injective
    apply (cancel_epi (μ U X Y)).1
    simp [← μ_natural_right]
  zero_whiskerRight {X Y Z} := by
    apply U.map_injective
    apply (cancel_epi (μ U Y X)).1
    simp [← μ_natural_left]
  whiskerLeft_add {X Y Z} f g := by
    apply U.map_injective
    apply (cancel_epi (μ U X Y)).1
    simp [← μ_natural_right]
  add_whiskerRight {X Y Z} f g := by
    apply U.map_injective
    apply (cancel_epi (μ U Y X)).1
    simp [← μ_natural_left]

omit [U.Additive] in
/-- The identities `X ◁ (r • f) = r • (X ◁ f)` and `(r • f) ▷ X = r • (f ▷ X)`
descend along an additive linear functor with epimorphic tensorators. -/
theorem monoidalLinearOfEpiTensorators (R : Type*) [CommSemiring R] [Linear R C] [Linear R D]
    [U.Linear R] [MonoidalPreadditive C] [MonoidalLinear R D] : MonoidalLinear R C where
  whiskerLeft_smul X Y Z r f := by
    apply U.map_injective
    apply (cancel_epi (μ U X _)).1
    simp [← μ_natural_right]
  smul_whiskerRight r Y Z f X := by
    apply U.map_injective
    apply (cancel_epi (μ U _ X)).1
    simp [← μ_natural_left]

end CatLib
