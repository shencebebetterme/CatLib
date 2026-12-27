/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Habiro.Taylor
public import CatLib.NumberTheory.Cyclotomic.Adic

/-! # Recovering an integral power series from the values of a unified element
-/

@[expose] public section
noncomputable section
namespace CatLib.HabiroRing

open Polynomial IdealCompletion

/-- Truncated expansion of a polynomial at `1`: for an integer polynomial `P`, an element `z` of
a commutative ring and any `n`, the value `P(z)` differs from the sum of the first `n` terms of
the expansion of `P` in powers of `z - 1` by a multiple of `(z - 1) ^ n` in `ℤ[z]`. -/
theorem aeval_sub_sum_taylor_one {A : Type*} [CommRing A] (P : ℤ[X]) (z : A) (n : ℕ) :
    ∃ c ∈ Algebra.adjoin ℤ {z},
      aeval z P - ∑ k ∈ Finset.range n, (((Polynomial.taylor 1 P).coeff k : ℤ) : A) * (z - 1) ^ k =
        (z - 1) ^ n * c := by
  set T := Polynomial.taylor 1 P with hT
  have hdvd : (X : ℤ[X]) ^ n ∣ T - ∑ k ∈ Finset.range n, C (T.coeff k) * X ^ k := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, finsetSum_coeff, Finset.sum_eq_single d]
    · simp
    · intro b _ hbd
      simp [coeff_X_pow, hbd.symm]
    · intro hd'
      exact absurd (Finset.mem_range.mpr hd) hd'
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨aeval z (R.comp (X - 1)), aeval_mem_adjoin_singleton ℤ z, ?_⟩
  have h1 : aeval (z - 1) T = aeval z P := by
    rw [hT, taylor_apply, aeval_comp]
    simp
  have h2 := congrArg (aeval (z - 1)) hR
  rw [map_sub, h1, map_sum, map_mul, map_pow, aeval_X] at h2
  rw [aeval_comp]
  simp only [map_sub, aeval_X, map_one]
  rw [← h2]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- The square `ev_ζ ∘ ι_1 = i ∘ ev_ζ` in elementary form: for an element `J` of the Habiro ring
and an element `ζ` of finite order of a commutative ring, the value `ev_ζ(J)` differs from the
`n`-th partial sum of the Taylor series `ι_1(J)` at `q - 1 = ζ - 1` by a multiple of
`(ζ - 1) ^ n` in `ℤ[ζ]`, for every `n`. -/
theorem eval_sub_sum_taylor_one {A : Type*} [CommRing A] {ζ : A} (hζ : IsOfFinOrder ζ)
    (J : HabiroRing ℤ) (n : ℕ) :
    ∃ c ∈ Algebra.adjoin ℤ {ζ},
      eval ζ hζ J - ∑ k ∈ Finset.range n,
        ((PowerSeries.coeff k (taylor (1 : ℤ) IsOfFinOrder.one J) : ℤ) : A) * (ζ - 1) ^ k =
        (ζ - 1) ^ n * c := by
  obtain ⟨P, hP⟩ := exists_proj_eq_mk J (max (orderOf ζ) n)
  obtain ⟨c, hc, h⟩ := aeval_sub_sum_taylor_one P ζ n
  refine ⟨c, hc, ?_⟩
  rw [eval_eq_aeval hζ (le_max_left _ _) hP, ← h]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : (k + 1) * orderOf (1 : ℤ) ≤ max (orderOf ζ) n := by
    rw [orderOf_one, mul_one]
    exact le_trans (Finset.mem_range.mp hk) (le_max_right _ _)
  rw [coeff_taylor_eq IsOfFinOrder.one hk' hP]
  simp

/-- For a root of prime-power order, evaluation is the unique `p`-adic limit of
the Taylor expansion at one. -/
theorem convergesAtPrime_iff {K : Type*} [Field K] [CharZero K] {ζ : K} {p e : ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hζ : IsPrimitiveRoot ζ (p ^ e))
    (x : HabiroRing ℤ) (t : K) :
    CyclotomicAdic.ConvergesAtPrime (taylor (1 : ℤ) IsOfFinOrder.one x) ζ p t ↔
      t = eval ζ (hζ.isOfFinOrder (pow_ne_zero _ hp.ne_zero)) x := by
  rw [← CyclotomicAdic.hasValue_iff_convergesAtPrime hp he hζ]
  have h := eval_sub_sum_taylor_one (hζ.isOfFinOrder (pow_ne_zero _ hp.ne_zero)) x
  exact ⟨fun ht => CyclotomicAdic.HasValue.unique hp he hζ ht h, fun ht => ht.symm ▸ h⟩

/-- An independently defined series agreeing with the root values for unbounded
primes is necessarily the Taylor expansion of the same unified element. -/
theorem eq_taylor_of_convergesAtPrime {K : Type*} [Field K] [CharZero K]
    (J : HabiroRing ℤ) {x : PowerSeries ℤ}
    (h : ∀ N : ℕ, ∃ p e : ℕ, N < p ∧ p.Prime ∧ e ≠ 0 ∧ ∃ ζ : K,
      IsPrimitiveRoot ζ (p ^ e) ∧ ∃ hζ : IsOfFinOrder ζ,
      CyclotomicAdic.ConvergesAtPrime x ζ p (eval ζ hζ J)) :
    x = taylor (1 : ℤ) IsOfFinOrder.one J := by
  refine CyclotomicAdic.powerSeries_ext (K := K) fun N => ?_
  obtain ⟨p,e,hN,hp,he,ζ,hζ,ho,hx⟩ := h N
  exact ⟨p,e,hN,hp,he,ζ,_,hζ,
    (CyclotomicAdic.hasValue_iff_convergesAtPrime hp he hζ _ _).mpr hx, eval_sub_sum_taylor_one ho J⟩

end CatLib.HabiroRing
