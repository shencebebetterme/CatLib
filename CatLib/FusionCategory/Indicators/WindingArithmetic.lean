/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:32:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GaloisTrace

/-! # Cyclotomic integers from pivotal rotations of arbitrary winding

Ng–Schauenburg, *Higher Frobenius–Schur indicators for pivotal categories*,
Theorem 5.1. The argument only requires the invariant space to be finite
dimensional. No semisimplicity of the ambient category is needed.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {N : ℕ} [NeZero N] (T : Module.End ℂ V) (period : T ^ N = 1)

include period in
/-- The trace of every power of `T` with `T ^ N = 1` is integral over `ℤ`
and belongs to `ℚ(ζ_N)`. -/
theorem finite_order_trace_pow_integral (a : ℕ) :
    IsIntegral ℤ (LinearMap.trace ℂ V (T ^ a)) ∧
      LinearMap.trace ℂ V (T ^ a) ∈ indicatorValueField ℂ N := by
  constructor
  · obtain ⟨z, root, tr⟩ := finite_order_trace_spectrum T period
    rw [tr]
    apply IsIntegral.sum
    intro i _
    have integral : IsIntegral ℤ (z i) := IsIntegral.of_pow (NeZero.pos N)
      (by rw [root]; exact isIntegral_one)
    exact integral.pow a
  · exact finiteOrderTrace_mem_indicatorValueField N _ (by rw [pow_right_comm, period, one_pow])

include period in
/-- Opposite powers have conjugate traces,
`a + b = N → conj (tr (T ^ a)) = tr (T ^ b)`. -/
theorem finite_order_trace_conj {a b : ℕ} (h : a + b = N) :
    conj (LinearMap.trace ℂ V (T ^ a)) = LinearMap.trace ℂ V (T ^ b) := by
  obtain ⟨z, root, tr⟩ := finite_order_trace_spectrum T period
  rw [tr, tr, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have unit : ‖z i ^ a‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (root i) (NeZero.ne N), one_pow]
  rw [← Complex.inv_eq_conj unit]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, h, root])

end Linear

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (p : PivotalStructure C) (X : C) (n : ℕ)
    [FiniteDimensional ℂ (𝟙_ C ⟶ tensorPowerObject X (n+1))]

/-- The winding-`a` trace `ν_{n+1,a}(X) = tr (R ^ a)` is a cyclotomic
integer in the field of `(n+1)`st roots of unity. -/
theorem cyclicRotationTrace_pow_integral (a : ℕ) :
    IsIntegral ℤ (LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p X n ^ a)) ∧
      LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p X n ^ a) ∈ indicatorValueField ℂ (n+1) :=
  finite_order_trace_pow_integral _ (cyclicRotationLinear_pow ℂ p
    (Iso.ext (pivotal_unit_component p)) X n) a

/-- Complementary windings satisfy `conj (ν_{n+1,a}(X)) = ν_{n+1,b}(X)`
when `a + b = n+1`. -/
theorem cyclicRotationTrace_conj {a b : ℕ} (h : a + b = n+1) :
    conj (LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p X n ^ a)) =
      LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p X n ^ b) :=
  finite_order_trace_conj _ (cyclicRotationLinear_pow ℂ p
    (Iso.ext (pivotal_unit_component p)) X n) h

end CatLib
