/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
/-! # The double centralizer theorem in numbers -/

namespace ModularData

open Finset Matrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {dual : I → I} {one : I} {S : Matrix I I k} {d : I → k}

/-- The key identity behind the double centralizer theorem (Müger, equation (3.1), cleared of
denominators).  Let `(K, K')` and `(K', K'')` both satisfy the conclusion of Lemma 2.13, let `K`
be closed under `dual`, and let `S * S` be `D` times the permutation matrix of `dual`.  Then for
every label `x`, the product of `∑ u ∈ K, d u ^ 2` and `∑ z ∈ K', d z ^ 2`, multiplied by `d x`
if `x ∈ K''` and by `0` otherwise, equals `D` multiplied by `d (dual x)` if `x ∈ K` and by `0`
otherwise. -/
theorem sum_dim_sq_mul_sum_dim_sq_mul_ite {D : k} {K K' K'' : Finset I}
    (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0)
    (hKdual : ∀ x ∈ K, dual x ∈ K)
    (hK : ∀ z, ∑ u ∈ K, d u * S z u = if z ∈ K' then d z * ∑ u ∈ K, d u ^ 2 else 0)
    (hK' : ∀ x, ∑ z ∈ K', d z * S x z = if x ∈ K'' then d x * ∑ z ∈ K', d z ^ 2 else 0)
    (x : I) :
    ((∑ u ∈ K, d u ^ 2) * ∑ z ∈ K', d z ^ 2) * (if x ∈ K'' then d x else 0) =
      D * (if x ∈ K then d (dual x) else 0) := by
  have hmem : dual x ∈ K ↔ x ∈ K :=
    ⟨fun h => by simpa [hdual x] using hKdual _ h, hKdual x⟩
  have h1 : ∑ z, S x z * ∑ u ∈ K, d u * S z u =
      (∑ u ∈ K, d u ^ 2) * ∑ z ∈ K', d z * S x z := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ K')]
    have hzero : ∑ z ∈ univ.filter (fun z => ¬ z ∈ K'), S x z * ∑ u ∈ K, d u * S z u = 0 :=
      sum_eq_zero fun z hz => by
        rw [hK z, ite_eq_right (mem_filter.mp hz).2, mul_zero]
    rw [hzero, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun z hz => ?_
    rw [hK z, ite_eq_left hz]
    ring
  have h2 : ∑ z, S x z * ∑ u ∈ K, d u * S z u = if x ∈ K then d (dual x) * D else 0 := by
    calc ∑ z, S x z * ∑ u ∈ K, d u * S z u
        = ∑ z, ∑ u ∈ K, S x z * (d u * S z u) :=
          sum_congr rfl fun z _ => mul_sum _ _ _
      _ = ∑ u ∈ K, ∑ z, S x z * (d u * S z u) := sum_comm
      _ = ∑ u ∈ K, d u * (S * S) x u := by
          refine sum_congr rfl fun u _ => ?_
          rw [Matrix.mul_apply, mul_sum]
          exact sum_congr rfl fun z _ => by ring
      _ = ∑ u ∈ K, if u = dual x then d (dual x) * D else 0 := by
          refine sum_congr rfl fun u _ => ?_
          rw [hSS]
          split_ifs with h
          · rw [h]
          · rw [mul_zero]
      _ = if x ∈ K then d (dual x) * D else 0 := by
          rw [sum_ite_eq' K (dual x) fun _ => d (dual x) * D]
          simp only [hmem]
  have h := h1.symm.trans h2
  rw [hK' x] at h
  split_ifs at h ⊢ with hx'' hx <;> linear_combination h

/-- **Double centralizer theorem, dimension part** (Müger, Theorem 3.2 (ii)), numerical form: in
the situation of `sum_dim_sq_mul_sum_dim_sq_mul_ite`, if `K` contains the unit label, the unit
label is its own dual, `d one ≠ 0` and `D ≠ 0`, then
`(∑ u ∈ K, d u ^ 2) * ∑ z ∈ K', d z ^ 2 = D`. -/
theorem sum_dim_sq_mul_sum_dim_sq {D : k} {K K' K'' : Finset I}
    (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0)
    (hKdual : ∀ x ∈ K, dual x ∈ K)
    (hK : ∀ z, ∑ u ∈ K, d u * S z u = if z ∈ K' then d z * ∑ u ∈ K, d u ^ 2 else 0)
    (hK' : ∀ x, ∑ z ∈ K', d z * S x z = if x ∈ K'' then d x * ∑ z ∈ K', d z ^ 2 else 0)
    (hdone : dual one = one) (hd1 : d one ≠ 0) (hD : D ≠ 0) (hone : one ∈ K) :
    (∑ u ∈ K, d u ^ 2) * ∑ z ∈ K', d z ^ 2 = D := by
  have h := sum_dim_sq_mul_sum_dim_sq_mul_ite hdual hSS hKdual hK hK' one
  rw [ite_eq_left hone, hdone] at h
  split_ifs at h with h1
  · exact mul_right_cancel₀ hd1 h
  · rw [mul_zero] at h
    exact absurd h.symm (mul_ne_zero hD hd1)

/-- **Double centralizer theorem** (Müger, Theorem 3.2 (i)), numerical form: in the situation of
`sum_dim_sq_mul_sum_dim_sq_mul_ite`, if `K` contains the unit label, the unit label is its own
dual, no `d x` vanishes and `D ≠ 0`, then `K'' = K`. -/
theorem double_centralizer_eq {D : k} {K K' K'' : Finset I}
    (hdual : Function.Involutive dual)
    (hSS : ∀ y z, (S * S) y z = if z = dual y then D else 0)
    (hd : ∀ x, d x ≠ 0) (hKdual : ∀ x ∈ K, dual x ∈ K)
    (hK : ∀ z, ∑ u ∈ K, d u * S z u = if z ∈ K' then d z * ∑ u ∈ K, d u ^ 2 else 0)
    (hK' : ∀ x, ∑ z ∈ K', d z * S x z = if x ∈ K'' then d x * ∑ z ∈ K', d z ^ 2 else 0)
    (hdone : dual one = one) (hD : D ≠ 0) (hone : one ∈ K) :
    K'' = K := by
  have hprod := sum_dim_sq_mul_sum_dim_sq (one := one) hdual hSS hKdual hK hK' hdone (hd one)
    hD hone
  ext x
  have h := sum_dim_sq_mul_sum_dim_sq_mul_ite hdual hSS hKdual hK hK' x
  rw [hprod] at h
  have h' := mul_left_cancel₀ hD h
  have hx := hd x
  have hx' := hd (dual x)
  by_cases hxK : x ∈ K <;> by_cases hxK'' : x ∈ K'' <;> simp_all

end ModularData
