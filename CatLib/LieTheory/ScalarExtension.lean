/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:43:11 +08:00
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.Complex.Module

/-! # Universal property of scalar extension for Lie homomorphisms -/

@[expose] public section

namespace CatLib.LieTheory
open TensorProduct
variable {R A L N : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
    [LieRing N] [LieAlgebra R N] [LieAlgebra A N] [IsScalarTower R A N]
/-- Extend `f : L →ₗ⁅R⁆ N` to an `A`-linear Lie homomorphism by sending
`a ⊗ₜ[R] x` to `a • f x` (Kirillov, Lemma 4.4). -/
noncomputable def liftLieBaseChange (f : L →ₗ⁅R⁆ N) : A ⊗[R] L →ₗ⁅A⁆ N where
  toLinearMap := f.toLinearMap.liftBaseChange A
  map_lie' := by
    intro x y
    change f.toLinearMap.liftBaseChange A ⁅x, y⁆ = ⁅f.toLinearMap.liftBaseChange A x, f.toLinearMap.liftBaseChange A y⁆
    induction x using TensorProduct.inductionOn with

    | add x z hx hz => simp only [add_lie, map_add, hx, hz]
    | tmul a x =>
      induction y using TensorProduct.inductionOn with

      | add y z hy hz => simp only [lie_add, map_add, hy, hz]
      | tmul b y => simp [LieAlgebra.ExtendScalars.bracket_tmul, smul_lie, lie_smul, smul_smul, mul_comm]

/-- An `A`-linear Lie homomorphism from the scalar extension is uniquely determined
by its restriction to the generators `1 ⊗ₜ[R] x`. -/
theorem liftLieBaseChange_unique (f : L →ₗ⁅R⁆ N) (g : A ⊗[R] L →ₗ⁅A⁆ N)
    (h : ∀ x : L, g (1 ⊗ₜ[R] x) = f x) : g = liftLieBaseChange f := by
  ext t
  induction t using TensorProduct.inductionOn with

  | add t s ht hs => simp [ht, hs]
  | tmul a x =>
    change g (a ⊗ₜ[R] x) = a • f x
    rw [show a ⊗ₜ[R] x = a • ((1 : A) ⊗ₜ[R] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, h]
section Intertwining

attribute [local instance 100] LieRing.ofAssociativeRing
variable {R A L V W : Type*} [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]
/-- An `A`-linear map intertwines two extended representations of `A ⊗[R] L`
precisely when it intertwines their restrictions to `L` (Kirillov, Lemma 4.4). -/
theorem intertwines_liftLieBaseChange_iff (f : L →ₗ⁅R⁆ Module.End A V)
    (g : L →ₗ⁅R⁆ Module.End A W) (T : V →ₗ[A] W) :
    (∀ z : A ⊗[R] L, ∀ v, T (liftLieBaseChange f z v) = liftLieBaseChange g z (T v)) ↔
      ∀ x : L, ∀ v, T (f x v) = g x (T v) := by
  constructor
  · intro h x v
    have he := h (1 ⊗ₜ[R] x) v
    change T ((1 : A) • f x v) = (1 : A) • g x (T v) at he
    simpa using he
  · intro h z v
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      change T (a • f x v) = a • g x (T v)
      rw [map_smul, h]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
end Intertwining

section SkewAdjoint

open Complex

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
/-- Every element of a complex star module has a unique expression `u + I • v`
with skew-adjoint `u` and `v`. For complex matrices this is Kirillov's Example 3.50. -/
theorem bijective_skewAdjoint_decomposition :
    Function.Bijective (fun p : skewAdjoint A × skewAdjoint A ↦ (p.1 : A) + I • (p.2 : A)) := by
  have hself (v : skewAdjoint A) : IsSelfAdjoint (I • (v : A)) :=
    Complex.isSelfAdjoint_I_smul_iff_mem_skewAdjoint.mpr v.property
  have hu (u : skewAdjoint A) : selfAdjointPart ℝ (u : A) = 0 :=
    LinearMap.congr_fun (selfAdjointPart_comp_subtype_skewAdjoint ℝ (A := A)) u
  constructor
  · rintro ⟨u,v⟩ ⟨u',v'⟩ eq
    change (u : A) + I • (v : A) = (u' : A) + I • (v' : A) at eq
    have hv := congrArg (selfAdjointPart ℝ (A := A)) eq
    simp only [map_add, hu, zero_add, (hself v).selfAdjointPart_apply ℝ,
      (hself v').selfAdjointPart_apply ℝ] at hv
    have hsv : I • (v : A) = I • (v' : A) := congrArg Subtype.val hv
    have hv' : v = v' := Subtype.ext ((smul_right_injective _ Complex.I_ne_zero) hsv)
    subst v'
    exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
  · intro a
    let v : skewAdjoint A := ⟨I • (- (selfAdjointPart ℝ a : A)),
      Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.mpr (selfAdjointPart ℝ a).property.neg⟩
    refine ⟨⟨skewAdjointPart ℝ a, v⟩, ?_⟩
    change (skewAdjointPart ℝ a : A) + I • (I • -(selfAdjointPart ℝ a : A)) = a
    simpa [smul_smul, add_comm] using StarModule.selfAdjointPart_add_skewAdjointPart ℝ a
end SkewAdjoint

end CatLib.LieTheory
