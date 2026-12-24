/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:40:03 +08:00
-/
module

public import CatLib.LinearAlgebra.TracePositiveNorm

/-! # The operator norm bound on states and equality

For a density `v v*` of trace one, attainment of the positive
endpoint by its expectation forces `v` to be an eigenvector.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A] {v : A}

theorem state_bound (hv : t (v * star v) = 1) (x : A) :
    ‖t (v * star v * x)‖ ≤ ht.schatten 0 x := by
  have a := ht.holder_mul (a := 1) (by simp) (v * star v) x
  have b := ht.schatten_square (star v)
  rw [star_star,hv,Complex.one_re] at b
  rwa [sub_self,b,one_mul] at a

theorem state_eigen (hv : t (v * star v) = 1) {x : A}
    (he : t (v * star v * x) = (ht.schatten 0 x : ℂ)) :
    x * v = (ht.schatten 0 x : ℂ) • v := by
  let r := ht.schatten 0 x
  have h : t (star v * (x*v)) = (r : ℂ) := by
    rw [← mul_assoc,ht.1,← mul_assoc,he]
  have b := pow_le_pow_left₀ (ht.schatten_nonneg _ _) (ht.schatten_left x v) 2
  rw [mul_pow,ht.schatten_two,ht.schatten_two,ht.1 (star v),hv,Complex.one_re,mul_one] at b
  symm
  apply ht.eq_of_re_pair
  rw [star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    map_smul,map_smul,ht.1 (star v) v,hv,h,Complex.star_def,Complex.conj_ofReal,
    smul_eq_mul,smul_eq_mul,mul_one,← Complex.ofReal_mul,Complex.ofReal_re]
  linarith

end CatLib.IsPositiveTrace
