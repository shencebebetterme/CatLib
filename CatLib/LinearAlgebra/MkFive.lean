/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.BilinearMap

@[expose] public section
/-! # Functions of five vectors that are linear in each of them -/

namespace LinearMap

variable (R : Type*) [CommSemiring R] {M₀ M₁ M₂ M₃ M₄ N : Type*}
  [AddCommMonoid M₀] [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [AddCommMonoid M₄] [AddCommMonoid N] [Module R M₀] [Module R M₁] [Module R M₂] [Module R M₃]
  [Module R M₄] [Module R N]

/-- The function `f` of five vectors, linear in each of them, as a linear map in the first
vector with values in the linear maps in the second vector with values in the linear maps in
the third, and so on. -/
def mk₅ (f : M₀ → M₁ → M₂ → M₃ → M₄ → N)
    (h₀ : ∀ v₁ v₂ v₃ v₄, IsLinearMap R fun v₀ => f v₀ v₁ v₂ v₃ v₄)
    (h₁ : ∀ v₀ v₂ v₃ v₄, IsLinearMap R fun v₁ => f v₀ v₁ v₂ v₃ v₄)
    (h₂ : ∀ v₀ v₁ v₃ v₄, IsLinearMap R fun v₂ => f v₀ v₁ v₂ v₃ v₄)
    (h₃ : ∀ v₀ v₁ v₂ v₄, IsLinearMap R fun v₃ => f v₀ v₁ v₂ v₃ v₄)
    (h₄ : ∀ v₀ v₁ v₂ v₃, IsLinearMap R fun v₄ => f v₀ v₁ v₂ v₃ v₄) :
    M₀ →ₗ[R] M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄ →ₗ[R] N :=
  IsLinearMap.mk' (fun v₀ => IsLinearMap.mk' (fun v₁ => IsLinearMap.mk' (fun v₂ =>
    IsLinearMap.mk' (fun v₃ => IsLinearMap.mk' (fun v₄ => f v₀ v₁ v₂ v₃ v₄) (h₄ v₀ v₁ v₂ v₃))
      ⟨fun x y => LinearMap.ext fun v₄ => (h₃ v₀ v₁ v₂ v₄).map_add x y,
        fun c x => LinearMap.ext fun v₄ => (h₃ v₀ v₁ v₂ v₄).map_smul c x⟩)
      ⟨fun x y => LinearMap.ext fun v₃ => LinearMap.ext fun v₄ => (h₂ v₀ v₁ v₃ v₄).map_add x y,
        fun c x => LinearMap.ext fun v₃ => LinearMap.ext fun v₄ =>
          (h₂ v₀ v₁ v₃ v₄).map_smul c x⟩)
      ⟨fun x y => LinearMap.ext fun v₂ => LinearMap.ext fun v₃ => LinearMap.ext fun v₄ =>
          (h₁ v₀ v₂ v₃ v₄).map_add x y,
        fun c x => LinearMap.ext fun v₂ => LinearMap.ext fun v₃ => LinearMap.ext fun v₄ =>
          (h₁ v₀ v₂ v₃ v₄).map_smul c x⟩)
      ⟨fun x y => LinearMap.ext fun v₁ => LinearMap.ext fun v₂ => LinearMap.ext fun v₃ =>
          LinearMap.ext fun v₄ => (h₀ v₁ v₂ v₃ v₄).map_add x y,
        fun c x => LinearMap.ext fun v₁ => LinearMap.ext fun v₂ => LinearMap.ext fun v₃ =>
          LinearMap.ext fun v₄ => (h₀ v₁ v₂ v₃ v₄).map_smul c x⟩

end LinearMap
