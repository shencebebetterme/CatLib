/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:23:03 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicExpansion
public import CatLib.NumberTheory.CyclotomicIntegerCriterion

/-! # A uniform length bound for cyclotomic integers of bounded house

We only need existence of a bound. Keep the small primes in a fixed base
conductor and use induction on twice the mean square for the other layers.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 900000

def Short (L : ℕ) (x : ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → ℂ), Fintype.card ι ≤ L ∧
    (∀ i, IsOfFinOrder (u i)) ∧ x = ∑ i, u i

variable {N m p L t : ℕ} {x : ℂ}

theorem Short.mono {K : ℕ} (h : Short L x) (le : L ≤ K) : Short K x := by
  obtain ⟨ι, f, u, hu, root, eq⟩ := h
  exact ⟨ι, f, u, hu.trans le, root, eq⟩

namespace Sample
variable {A : Sample N}

theorem Expansion.assemble (E : A.Expansion m p x) (b : ℕ) (card : E.support.card ≤ b)
    (h : ∀ i ∈ E.support, Short L (E.a i)) : Short (b * L) x := by
  choose ι f u hu using fun i : E.support => h i.val i.property
  let := f
  refine ⟨Σ i : E.support, ι i, inferInstance, fun j => E.w ^ j.1.val.val * u j.1 j.2,
    ?_, fun j => E.root.pow.mul ((hu j.1).2.1 j.2), ?_⟩
  · rw [Fintype.card_sigma]
    exact (sum_le_sum fun i _ => (hu i).1).trans (by
      rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
      exact Nat.mul_le_mul_right L card)
  apply E.eq.trans
  rw [Fintype.sum_sigma, eval]
  dsimp only
  simp_rw [← mul_sum, ← fun i => (hu i).2.2]
  rw [show (∑ i : E.support, E.w ^ i.val.val * E.a i.val) = ∑ i ∈ E.support, E.w ^ i.val * E.a i from
    sum_attach E.support (fun i => E.w ^ i.val * E.a i)]
  exact (sum_subset (subset_univ E.support) (fun i _ hi => by
    have z : E.a i = 0 := by simpa [Expansion.support] using hi
    rw [z, mul_zero])).symm

theorem Expansion.single (E : A.Expansion m p x) (hi : E.support.card ≤ 1)
    (i : Fin p) (h : i ∈ E.support) : A.mass (E.a i) = A.mass x := by
  have eq : x = E.w ^ i.val * E.a i := by
    apply E.eq.trans
    rw [eval]
    apply sum_eq_single_of_mem i (mem_univ _)
    intro j _ ne
    by_cases z : E.a j = 0
    · rw [z, mul_zero]
    exact (ne (card_le_one.mp hi j (mem_filter.mpr ⟨mem_univ _, z⟩) i h)).elim
  obtain ⟨d, hd, root⟩ := isOfFinOrder_iff_pow_eq_one.mp E.root
  apply Eq.trans _ (congrArg A.mass eq.symm)
  rw [A.mass_unit (by rw [pow_right_comm, root, one_pow]) hd]

private theorem base (A : Sample N) (hx : x ∈ R 1) (ht : 2 * A.mass x ≤ t) :
    Short (t + 1) x := by
  obtain ⟨k, rfl⟩ := integer_of_fixed_complex (integral (by decide) hx) fun σ =>
    ring_ext (σ := σ.toRingEquiv.toRingHom) (τ := RingHom.id ℂ)
      (fun z hz => by rw [show z = 1 by simpa using hz, map_one, map_one]) hx
  have e : A.mass (k : ℂ) = (k : ℝ) ^ 2 := by
    have ne : (A.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.nonempty.ne'
    simp [mass, Complex.norm_intCast, sq_abs, ne]
  rw [e] at ht
  have card : k.natAbs ≤ t + 1 := by
    have h : |(k : ℝ)| ≤ (t : ℝ) + 1 := by rw [abs_le]; constructor <;> nlinarith
    have he : |k| ≤ (↑t : ℤ) + 1 := by exact_mod_cast h
    rw [← Int.natCast_natAbs] at he
    omega
  by_cases pos : 0 ≤ k
  · refine ⟨Fin k.natAbs, inferInstance, fun _ => 1, by simpa, fun _ => isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, one_pow _⟩, ?_⟩
    simp [abs_of_nonneg pos]
  refine ⟨Fin k.natAbs, inferInstance, fun _ => -1, by simpa, fun _ =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩, ?_⟩
  simp [abs_of_neg (lt_of_not_ge pos)]

/-- At a fixed conductor the coarse bound at each step suffices. -/
theorem fixed (n : ℕ) (hn : 0 < n) (t : ℕ) :
    ∃ L, ∀ {N} (A : Sample N), n ∣ N → ∀ x ∈ R n, 2 * A.mass x ≤ t → Short L x := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      exact ⟨t + 1, fun A _ _ hx ht => base A hx ht⟩
    obtain ⟨p, hp, m, eq⟩ := Nat.exists_prime_and_dvd one
    rw [Nat.mul_comm] at eq
    have hm : 0 < m := Nat.pos_of_mul_pos_right (eq ▸ hn : 0 < m * p)
    obtain ⟨L, H⟩ := ih m (by rw [eq]; exact lt_mul_of_one_lt_right hm hp.one_lt) hm (2 * t)
    subst n
    refine ⟨p * L, fun A dv x hx ht => ?_⟩
    obtain ⟨E⟩ := A.expansion hm hp dv hx
    refine E.assemble p (by simpa using card_le_univ E.support) (L := L) fun i _ => ?_
    apply H A ((dvd_mul_right m p).trans dv) _ (E.mem i)
    have b := (single_le_sum (f := fun j => A.mass (E.a j)) (fun j _ => A.mass_nonneg _)
      (mem_univ i)).trans (E.bound.trans ht)
    push_cast
    linarith

/-- Keep all primes up to `T(T+1)` in the base. For a nonsplitting layer
the induction on the remaining conductor suffices. -/
theorem uniform (T B : ℕ) (hB : 0 < B) (small : ∀ p : ℕ, p.Prime → p ≤ T * (T + 1) → p ∣ B)
    (t : ℕ) (ht : t ≤ T) :
    ∃ L, ∀ (k : ℕ), 0 < k → ∀ {N} (A : Sample N), B * k ∣ N →
      ∀ x ∈ R (B * k), 2 * A.mass x ≤ t → Short L x := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    obtain ⟨L, H⟩ := fixed B hB t
    obtain ⟨K, G⟩ : ∃ K, ∀ k : ℕ, 0 < k → ∀ {N} (A : Sample N), B * k ∣ N →
        ∀ x ∈ R (B * k), 2 * A.mass x + 1 ≤ t → Short K x := by
      by_cases tz : t = 0
      · exact ⟨0, fun _ _ {_} A _ x _ h => by subst t; norm_num at h; linarith [A.mass_nonneg x]⟩
      obtain ⟨K, hk⟩ := ih (t - 1) (by omega) (by omega)
      refine ⟨K, fun k pos {_} A dv x hx h => hk k pos A dv x hx ?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      linarith
    refine ⟨max L (t * K), ?_⟩
    intro k
    induction k using Nat.strong_induction_on with
    | h k recK =>
      intro pos N A dv x hx bound
      by_cases one : k = 1
      · rw [one, mul_one] at dv hx
        exact (H A dv x hx bound).mono (le_max_left ..)
      obtain ⟨p, hp, l, e⟩ := Nat.exists_prime_and_dvd one
      rw [Nat.mul_comm] at e
      have hl : 0 < l := Nat.pos_of_mul_pos_right (e ▸ pos : 0 < l * p)
      have lt : l < k := by rw [e]; exact lt_mul_of_one_lt_right hl hp.one_lt
      rw [e, ← mul_assoc] at dv hx
      obtain ⟨E⟩ := A.expansion (Nat.mul_pos hB hl) hp dv hx
      have sub := (dvd_mul_right (B * l) p).trans dv
      by_cases split : 1 < E.support.card
      · have big : p ∣ B * l ∨ t * (t + 1) < p := by
          by_cases sm : p ≤ T * (T + 1)
          · exact .inl (dvd_mul_of_dvd_left (small p hp sm) _)
          exact .inr (lt_of_le_of_lt (Nat.mul_le_mul ht (Nat.add_le_add_right ht 1)) (by omega))
        have card := (E.card_le sub).trans (E.bound.trans bound)
        exact (E.assemble t (by exact_mod_cast card) (fun i hi =>
          G l hl A sub _ (E.mem i) (E.decrease sub t bound big split hi))).mono (le_max_right ..)
      have single := le_of_not_gt split
      simpa only [one_mul] using E.assemble 1 single (fun i hi =>
        recK l lt hl A sub _ (E.mem i) (by rw [E.single single i hi]; exact bound))

end Sample

/-- The bounded-length property for cyclotomic integers, with no
restriction on the degrees of their fields. -/
theorem bounded_length (b : ℝ) :
    ∃ L, ∀ x : ℂ, IsCyclotomicInteger x → (∀ σ : Aut, ‖σ x‖ ≤ b) → Short L x := by
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * b ^ 2)
  let B := Nat.factorial (T * (T + 1))
  have hB : 0 < B := Nat.factorial_pos _
  obtain ⟨L, H⟩ := Sample.uniform T B hB (fun p hp h => Nat.dvd_factorial hp.pos h) T le_rfl
  refine ⟨L, ?_⟩
  rintro x ⟨n, u, hn, hu, hx⟩ bound
  obtain ⟨A⟩ := sample (Nat.mul_pos hB hn)
  have mem : x ∈ R n :=
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (root_mem hu.pow_eq_one))) hx
  refine H n hn A dvd_rfl x (ring_mono (dvd_mul_left n B) mem) ?_
  exact (mul_le_mul_of_nonneg_left (A.mass_le (fun σ =>
    pow_le_pow_left₀ (norm_nonneg _) (bound σ) 2)) (by norm_num : (0 : ℝ) ≤ 2)).trans hT.le

end CatLib.CyclotomicMean
