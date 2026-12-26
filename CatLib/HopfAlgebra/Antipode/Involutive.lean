/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The antipode of a commutative or cocommutative Hopf algebra is an involution.
-/
public import Mathlib.RingTheory.HopfAlgebra.Convolution

@[expose] public section
/-! # The antipode of a commutative or cocommutative Hopf algebra -/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Hopf

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- If `∑ S(a₂) a₁ = ε(a) 1` for all `a`, then the antipode is an involution. -/
theorem antipode_antipode_of_sum_antipode_mul
    (h : ∀ a : A, ∑ i ∈ (ℛ R a).index, antipode R ((ℛ R a).right i) * (ℛ R a).left i =
      algebraMap R A (counit a)) (a : A) :
    antipode R (antipode R a) = a := by
  have h1 : toConv (antipode R (A := A)) * toConv (antipode R ∘ₗ antipode R) = 1 := by
    ext c
    rw [(ℛ R c).convMul_apply, LinearMap.convOne_apply]
    simp only [LinearMap.comp_apply]
    simp only [← antipode_mul_antidistrib, ← map_sum, h c]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
  have h2 := left_inv_eq_right_inv LinearMap.id_mul_antipode h1
  exact (LinearMap.congr_fun (congrArg WithConv.ofConv h2) a).symm

/-- The antipode of a commutative Hopf algebra is an involution. -/
theorem antipode_antipode_of_comm {A : Type*} [CommSemiring A] [HopfAlgebra R A] (a : A) :
    antipode R (antipode R a) = a := by
  refine antipode_antipode_of_sum_antipode_mul (fun c => ?_) a
  simp only [mul_comm (antipode R _)]
  exact sum_mul_antipode_eq_algebraMap_counit (ℛ R c)

end Hopf
