/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:44:55 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Tower.BaseExpectation

/-! # A Bessel inequality for relative commutants

In a Jones tower, trace orthogonality on the relative commutant implies
orthogonality for the base-valued inner product. Test the resulting
projection against a frame of the whole level to bound the cardinality
of an orthonormal family by the index raised to the level.
-/

@[expose] public section
namespace CatLib.Subfactor.Tower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {k : ℕ} {ι : Type*} [Fintype ι]

private theorem tr_mul_baseExp (h : IsAlgebraicJonesTower T e tr) {x z : B}
    (hx : x ∈ T k) (hz : z ∈ T 0) : tr (z * baseExp T tr k x) = tr (z * x) := by
  rw [h.tr_mul_comm 0 z hz _ (baseExp_mem hx), tr_baseExp_mul h hx hz,
    h.tr_mul_comm k x hx z (h.mono_le (Nat.zero_le k) hz)]

private theorem tr_baseExp_pair (h : IsAlgebraicJonesTower T e tr) {x y : B}
    (hx : x ∈ T k) (hy : y ∈ T k) :
    tr (star (x * baseExp T tr k (star x * y)) * y) =
      tr (star x * (y * baseExp T tr k (star y * x))) := by
  have hc : baseExp T tr k (star y * x) ∈ T k :=
    h.mono_le (Nat.zero_le k) (baseExp_mem (mul_mem (star_mem hy) hx))
  rw [star_mul, ← baseExp_star h (mul_mem (star_mem hx) hy), star_mul, star_star,
    mul_assoc, h.tr_mul_comm k _ hc _ (mul_mem (star_mem hx) hy), mul_assoc]

theorem baseExp_bessel (h : IsAlgebraicJonesTower T e tr)
    (hc₀ : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    [DecidableEq ι] (x : ι → B)
    (hx : ∀ i, x i ∈ relativeCommutant (T 0) (T k))
    (ho : ∀ i j, tr (star (x i) * x j) = if i = j then 1 else 0) {y : B} (hy : y ∈ T k) :
    (∑ i, tr (star (x i) * (y * baseExp T tr k (star y * x i)))).re ≤
      (tr (star y * y)).re := by
  have hm (i : ι) : x i ∈ T k := (StarSubalgebra.mem_inf.mp (hx i)).2
  let c (i : ι) := baseExp T tr k (star (x i) * y)
  have hc (i : ι) : c i ∈ T 0 := baseExp_mem (mul_mem (star_mem (hm i)) hy)
  let p := ∑ i, x i * c i
  have hp : p ∈ T k :=
    sum_mem fun i _ => mul_mem (hm i) (h.mono_le (Nat.zero_le k) (hc i))
  have hcoeff (i : ι) : tr (star (x i * c i) * p) = tr (star (x i * c i) * y) := by
    have hterm (j : ι) : tr (star (x i * c i) * (x j * c j)) =
        if i = j then tr (star (c i) * c i) else 0 := by
      have ht := mul_mem (star_mem (hm i)) (hm j)
      rw [star_mul, ← mul_assoc, mul_assoc (star (c i)), mul_assoc,
        h.tr_mul_comm k _ (h.mono_le (Nat.zero_le k) (star_mem (hc i))) _
          (mul_mem ht (h.mono_le (Nat.zero_le k) (hc j))),
        mul_assoc, ← tr_baseExp_mul h ht (mul_mem (hc j) (star_mem (hc i))),
        baseExp_central h hc₀ (mul_mem (star_mem (hx i)) (hx j)), ho]
      split
      · subst j
        rw [one_smul, one_mul, h.tr_mul_comm 0 _ (hc i) _ (star_mem (hc i))]
      · rw [zero_smul, zero_mul, map_zero]
    unfold p
    rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl fun j _ => hterm j,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), star_mul, mul_assoc]
    exact tr_mul_baseExp h (mul_mem (star_mem (hm i)) hy) (star_mem (hc i))
  have heq : tr (star p * p) = tr (star p * y) := by
    change tr (star (∑ i, x i * c i) * p) = tr (star (∑ i, x i * c i) * y)
    rw [star_sum, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hcoeff i
  have hv : tr (star y * p) = starRingEnd ℂ (tr (star p * y)) := by
    rw [← h.tr_star (mul_mem (star_mem hp) hy), star_mul, star_star]
  have ha : tr (star p * y) = ∑ i, tr (star (x i) * (y * baseExp T tr k (star y * x i))) := by
    unfold p
    rw [star_sum, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ => tr_baseExp_pair h (hm i) hy
  have hn := h.re_tr_star_mul_self_nonneg (sub_mem hy hp)
  rw [star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, heq, hv,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.conj_re] at hn
  rw [← ha]
  linarith

/-- The cardinality bound holds for every finite trace-orthonormal family. -/
theorem card_le_index_pow (h : IsAlgebraicJonesTower T e tr)
    (hs : ∀ i, ∃ (n : ℕ) (a : Fin n → B), IsBasisPairAt T e i a fun j => star (a j))
    (hc₀ : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    [DecidableEq ι] (x : ι → B)
    (hx : ∀ i, x i ∈ relativeCommutant (T 0) (T k))
    (ho : ∀ i j, tr (star (x i) * x j) = if i = j then 1 else 0) :
    (Fintype.card ι : ℝ) ≤ ((tr (e 1))⁻¹ ^ k).re := by
  obtain ⟨J, fJ, b, hb, hexp, hsum⟩ := exists_baseFrame h hs k
  have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ => baseExp_bessel h hc₀ x hx ho (hb j)
  rw [← Complex.re_sum, ← Complex.re_sum, Finset.sum_comm] at hle
  have heq (i : ι) :
      ∑ j, tr (star (x i) * (b j * baseExp T tr k (star (b j) * x i))) = 1 := by
    rw [← map_sum, ← Finset.mul_sum, hexp _ (StarSubalgebra.mem_inf.mp (hx i)).2,
      ho, ite_eq_left rfl]
  have ht (j : J) : tr (star (b j) * b j) = tr (b j * star (b j)) :=
    h.tr_mul_comm k _ (star_mem (hb j)) _ (hb j)
  rw [Finset.sum_congr rfl fun i _ => heq i, Finset.sum_congr rfl fun j _ => ht j,
    ← map_sum, hsum, map_smul, h.tr_one] at hle
  simpa using hle

end CatLib.Subfactor.Tower
