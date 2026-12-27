/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Habiro.Factorization
public import CatLib.CommutativeAlgebra.SpanPair

/-! # Cyclotomic separation in the integral Habiro ring

Congruences along a prime edge propagate infinite-order
vanishing to every cyclotomic polynomial. An infinite family of adjacent
orders already supplies such vanishing at a single vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.HabiroRing

open Polynomial IdealCompletion

variable {P : ℕ → ℤ[X]}

/-- Along a coherent sequence, divisibility by `Φ_n ^ j` does not depend on the level
`≥ j * n`. -/
theorem cyclotomic_pow_dvd_iff_of_le (hP : ∀ M N, M ≤ N → qPochhammer (X : ℤ[X]) M ∣ P N - P M)
    {n j M N : ℕ} (hn : 0 < n) (hM : j * n ≤ M) (hMN : M ≤ N) :
    cyclotomic n ℤ ^ j ∣ P N ↔ cyclotomic n ℤ ^ j ∣ P M := by
  have h := (cyclotomic_pow_dvd_qPochhammer (R := ℤ) hn hM).trans (hP M N hMN)
  exact ⟨fun h' => by simpa using dvd_sub h' h, fun h' => by simpa using dvd_add h h'⟩

/-- If a power of `Φ_m` lies in the ideal `(p, Φ_n)` for an integer `p > 1`, then a coherent
sequence vanishing to infinite order at `Φ_m` vanishes to infinite order at `Φ_n`. -/
theorem cyclotomic_pow_dvd_of_pow_mem_span_pair
    (hP : ∀ M N, M ≤ N → qPochhammer (X : ℤ[X]) M ∣ P N - P M) {m n p c : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : 1 < p) (hmn : cyclotomic m ℤ ^ c ∈ Ideal.span {C (p : ℤ), cyclotomic n ℤ})
    (hV : ∀ j, cyclotomic m ℤ ^ j ∣ P (j * m)) (j : ℕ) : cyclotomic n ℤ ^ j ∣ P (j * n) := by
  refine dvd_of_forall_exists_mem_span_pair ((cyclotomic.monic n ℤ).pow j) fun B =>
    ⟨(p : ℤ) ^ B, ?_, ?_⟩
  · rw [abs_pow, Nat.abs_cast]
    exact_mod_cast Nat.lt_pow_self hp
  · have h1 : cyclotomic m ℤ ^ (c * (B + j)) ∣ P (max (c * (B + j) * m) (j * n)) :=
      (cyclotomic_pow_dvd_iff_of_le hP hm le_rfl (le_max_left _ _)).mpr (hV _)
    have h2 := pow_add_mem_span_pair hmn B j
    rw [← pow_mul] at h2
    have h3 := Ideal.mem_of_dvd _ h1 h2
    have h4 : P (max (c * (B + j) * m) (j * n)) - P (j * n) ∈
        Ideal.span {C (p : ℤ) ^ B, cyclotomic n ℤ ^ j} :=
      Ideal.mem_of_dvd _ ((cyclotomic_pow_dvd_qPochhammer (R := ℤ) hn le_rfl).trans
        (hP _ _ (le_max_right _ _))) (Ideal.subset_span (by simp))
    have h5 := sub_mem h3 h4
    rwa [sub_sub_cancel, ← C_pow] at h5

/-- A coherent sequence vanishes to infinite order at `Φ_n`, `n ≥ 1`, if and only if it does
at `Φ_1 = q - 1`: one passes between `n` and `n p`, `p` prime, using `Φ_{n p} ≡ Φ_n ^ c`
modulo `p`. -/
theorem forall_cyclotomic_pow_dvd_iff (hP : ∀ M N, M ≤ N → qPochhammer (X : ℤ[X]) M ∣ P N - P M) {n : ℕ}
    (hn : 0 < n) :
    (∀ j, cyclotomic n ℤ ^ j ∣ P (j * n)) ↔ ∀ j, cyclotomic 1 ℤ ^ j ∣ P (j * 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · rfl
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
    have hkn : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left hk0 hp.one_lt
    rw [← ih k hkn hk0]
    have hn' : n = k * n.minFac := by rw [mul_comm]; exact hk
    obtain ⟨c, hc⟩ := exists_cyclotomic_pow_mem_span_pair hp k
    have hdown := cyclotomic_mul_prime_pow_mem_span_pair hp k (e := 1) (j := 1) one_pos
      (by rw [pow_one]; exact hp.two_le)
    rw [pow_one, pow_one, ← hn'] at hdown
    rw [← hn'] at hc
    exact ⟨fun h => cyclotomic_pow_dvd_of_pow_mem_span_pair hP hn hk0 hp.one_lt
        (c := 1) (by rwa [pow_one]) h,
      fun h => cyclotomic_pow_dvd_of_pow_mem_span_pair hP hk0 hn hp.one_lt hc h⟩

/-- A coherent sequence vanishing to infinite order at every `Φ_n` is divisible by `(q)_N` at
each level `N`. -/
theorem qPochhammer_dvd_of_forall_cyclotomic_pow_dvd
    (hP : ∀ M N, M ≤ N → qPochhammer (X : ℤ[X]) M ∣ P N - P M)
    (hV : ∀ n, 0 < n → ∀ j, cyclotomic n ℤ ^ j ∣ P (j * n)) (N : ℕ) : qPochhammer (X : ℤ[X]) N ∣ P N := by
  refine qPochhammer_dvd_of_cyclotomic_pow_dvd fun d hd => ?_
  obtain ⟨hd1, -⟩ := Finset.mem_Icc.mp hd
  exact (cyclotomic_pow_dvd_iff_of_le hP hd1 le_rfl (Nat.div_mul_le_self N d)).mpr
    (hV d hd1 (N / d))

/-- The limit point argument: a coherent sequence divisible by `Φ_m` at level `m` for
infinitely many `m` of the form `n p^e`, with `p` prime and `e ≥ 1`, vanishes to infinite
order at `Φ_n`. -/
theorem cyclotomic_pow_dvd_of_infinite (hP : ∀ M N, M ≤ N → qPochhammer (X : ℤ[X]) M ∣ P N - P M) {n : ℕ}
    (hn : 0 < n) {S : Set ℕ} (hS : S.Infinite)
    (hadj : ∀ m ∈ S, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = n * p ^ e)
    (hE : ∀ m ∈ S, cyclotomic m ℤ ∣ P m) (j : ℕ) : cyclotomic n ℤ ^ j ∣ P (j * n) := by
  choose! p e hpe using hadj
  refine dvd_of_forall_exists_mem_span_pair ((cyclotomic.monic n ℤ).pow j) fun B => ?_
  have hS' : (S \ (Finset.range (2 * n * j) : Set ℕ)).Infinite :=
    hS.sdiff (Finset.finite_toSet _)
  obtain ⟨T, hTS, hTcard⟩ := hS'.exists_subset_card_eq (B + 1)
  have hT : ∀ m ∈ T, m ∈ S ∧ 2 * n * j ≤ m := fun m hm => by
    have := hTS hm
    simpa using this
  have hpos : ∀ m ∈ T, 0 < m := fun m hm => by
    obtain ⟨hp, he, hm'⟩ := hpe m (hT m hm).1
    rw [hm']
    exact Nat.mul_pos hn (pow_pos hp.pos _)
  refine ⟨∏ m ∈ T, (p m : ℤ), ?_, ?_⟩
  · rw [← Nat.cast_prod, Nat.abs_cast]
    have h2 : 2 ^ (B + 1) ≤ ∏ m ∈ T, p m := by
      rw [← hTcard]
      exact Finset.pow_card_le_prod T p 2 fun m hm => (hpe m (hT m hm).1).1.two_le
    have h3 : B < 2 ^ (B + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact_mod_cast h3.trans_le h2
  · have h1 : ∏ m ∈ T, cyclotomic m ℤ ∈
        Ideal.span {∏ m ∈ T, C (p m : ℤ), cyclotomic n ℤ ^ j} := by
      refine prod_mem_span_pair T _ _ fun m hm => ?_
      obtain ⟨hp, he, hm'⟩ := hpe m (hT m hm).1
      have hj : 2 * j ≤ p m ^ e m := by
        have h := (hT m hm).2
        rw [hm', mul_comm 2 n, mul_assoc] at h
        exact Nat.le_of_mul_le_mul_left h hn
      have := cyclotomic_mul_prime_pow_mem_span_pair hp n he hj
      rwa [← hm'] at this
    have h2 : ∏ m ∈ T, cyclotomic m ℤ ∣ P (max (T.sup id) (j * n)) := by
      refine Finset.prod_dvd_of_isRelPrime (fun a ha b hb hab =>
        isRelPrime_cyclotomic (hpos a ha) (hpos b hb) hab) fun m hm => ?_
      have hle : m ≤ max (T.sup id) (j * n) :=
        (Finset.le_sup (f := id) hm).trans (le_max_left _ _)
      have := (cyclotomic_pow_dvd_iff_of_le hP (j := 1) (hpos m hm) (by rw [one_mul]) hle).mpr
        (by rw [pow_one]; exact hE m (hT m hm).1)
      rwa [pow_one] at this
    have h3 := Ideal.mem_of_dvd _ h2 h1
    have h4 : P (max (T.sup id) (j * n)) - P (j * n) ∈
        Ideal.span {∏ m ∈ T, C (p m : ℤ), cyclotomic n ℤ ^ j} :=
      Ideal.mem_of_dvd _ ((cyclotomic_pow_dvd_qPochhammer (R := ℤ) hn le_rfl).trans
        (hP _ _ (le_max_right _ _))) (Ideal.subset_span (by simp))
    have h5 := sub_mem h3 h4
    rwa [sub_sub_cancel, ← map_prod] at h5

/-- Vanishing to infinite order at any one cyclotomic polynomial suffices. -/
theorem eq_zero_of_cyclotomic_pow_dvd {f : HabiroRing ℤ}
    (hP : ∀ N, proj N f = Ideal.Quotient.mk _ (P N))
    (hc : ∀ M N, M ≤ N → qPochhammer X M ∣ P N - P M)
    {n : ℕ} (hn : 0 < n) (h : ∀ j, cyclotomic n ℤ ^ j ∣ P (j * n)) : f = 0 := by
  have h₁ := (forall_cyclotomic_pow_dvd_iff hc hn).mp h
  refine IdealCompletion.ext fun N => ?_
  rw [hP N, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact qPochhammer_dvd_of_forall_cyclotomic_pow_dvd hc
    (fun d hd => (forall_cyclotomic_pow_dvd_iff hc hd).mpr h₁) N

end CatLib.HabiroRing
