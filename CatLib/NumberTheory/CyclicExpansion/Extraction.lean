/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.CyclicExpansion.Basic
public import CatLib.NumberTheory.ConjugateSum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Recovering Laurent coefficients by averaging over conjugates
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicExpansion
open scoped LaurentPolynomial
open Finset

/-- A weighted sum of conjugate sums of powers of a primitive `2p`-th root with distinct exponents
of size `O(p)`: boundedly many exponents give a root of small order, the others give little. -/
theorem norm_sum_conjugateSum_le {M p : ℕ} [NeZero M] (hp : 0 < p) {a : ℂˣ}
    (ha : IsPrimitiveRoot a (2 * p)) (hM : 2 * p ∣ M) {κ : Type*} (S : Finset κ) (g : κ → ℤ)
    (hg : Set.InjOn g S) (G : ℕ) (hG : ∀ k ∈ S, |g k| ≤ G * p) (w : κ → ℂ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ k ∈ S, ‖w k‖ ≤ W) {B : ℕ} (hB : 0 < B) :
    ‖∑ k ∈ S, w k * conjugateSum M ((a ^ g k : ℂˣ) : ℂ)‖ ≤
      M.totient * W * ((2 * G * (2 * B).factorial + 1 : ℕ) + (S.card : ℝ) / B) := by
  classical
  set N := (2 * B).factorial
  have hpow : ∀ k : ℤ, ((a ^ k : ℂˣ) : ℂ) ^ M = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast,
      (ha.pow_eq_one_iff_dvd M).2 hM, one_zpow, Units.val_one]
  set T := S.filter fun k => ((a ^ g k : ℂˣ) : ℂ) ^ N = 1
  have hT : T.card ≤ 2 * G * N + 1 := by
    refine le_trans (card_le_card_of_injOn (fun k => g k * N / (2 * p : ℤ))
      (t := Icc (-(G * N : ℤ)) (G * N)) (fun k hk => ?_) fun x hx y hy hxy => ?_) ?_
    · rw [mem_coe, mem_filter] at hk
      have h1 := abs_le.1 (hG k hk.1)
      rw [mem_coe, mem_Icc]
      constructor
      · rw [Int.le_ediv_iff_mul_le (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℤ) N, Nat.cast_nonneg (α := ℤ) G]
      · refine Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul (by positivity)).2 ?_)
        nlinarith [Nat.cast_nonneg (α := ℤ) N, Nat.cast_nonneg (α := ℤ) G]
    · rw [mem_coe, mem_filter] at hx hy
      have hd : ∀ k, ((a ^ g k : ℂˣ) : ℂ) ^ N = 1 → (2 * p : ℤ) ∣ g k * N := fun k h => by
        rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← zpow_natCast, ← zpow_mul,
          ha.zpow_eq_one_iff_dvd] at h
        exact_mod_cast h
      have h3 : g x * N = g y * N := by
        simp only at hxy
        rw [← Int.mul_ediv_cancel' (hd x hx.2), ← Int.mul_ediv_cancel' (hd y hy.2), hxy]
      exact hg hx.1 hy.1 (mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _) h3)
    · rw [Int.card_Icc, show (G * N : ℤ) + 1 - -(G * N : ℤ) = ((2 * G * N + 1 : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
  refine (norm_sum_le_of_le S (n := fun k => (M.totient : ℝ) * W *
    ((if k ∈ T then 1 else 0) + (B : ℝ)⁻¹)) fun k hk => ?_).trans ?_
  · rw [norm_mul, mul_comm (M.totient : ℝ) W, mul_assoc]
    refine mul_le_mul (hw k hk) ?_ (norm_nonneg _) hW
    obtain ⟨h1, h2⟩ := norm_conjugateSum_le (hpow (g k)) B
    split_ifs with hkT
    · exact h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (le_add_of_nonneg_right (by positivity)))
    · rw [zero_add, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h2 fun h => hkT (mem_filter.2 ⟨hk, h⟩)
  · rw [← mul_sum, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
    exact_mod_cast le_trans (card_le_card fun k hk => (mem_filter.1 hk).2) hT

set_option maxHeartbeats 1800000 in
/-- Averaging a cyclic expansion over the conjugates of the root gives the coefficient of `T ^ m`,
up to an error as small as we please. -/
theorem exists_conjugateSum_approx {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P)
    (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, Even p → ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) → ∀ (M : ℕ) [NeZero M],
      2 * p ∣ M →
      ‖∑ s : (ZMod M)ˣ, t p (a ^ (s : ZMod M).val) *
          (((a ^ (-m)) ^ (s : ZMod M).val : ℂˣ) : ℂ) - (P.coeff m : ℂ) * M.totient‖ ≤
        ε * M.totient := by
  classical
  obtain ⟨β, f, hf, C, p₁, hC⟩ := h
  choose Mb Rb hMb hRb using fun α => exists_bound (hf α)
  set R₀ := ∑ α, Rb α
  set M₀ := ∑ α, Mb α
  set L := ∑ l ∈ P.coeff.support, l.natAbs
  set A₀ := ∑ l ∈ P.coeff.support, (P.coeff l).natAbs
  set G := 2 * β * R₀ + 2 * β + L + m.natAbs + 2
  set E : ℝ := A₀ * (P.coeff.support.card + 1) + M₀ * (2 * β * (2 * R₀ + 1)) + 2 * |C|
  obtain ⟨B', hB'⟩ := exists_nat_gt (2 * E / ε)
  set B := B' + 1 with hBdef
  set N := (2 * B).factorial
  obtain ⟨p₂, hp₂⟩ := exists_nat_gt (2 * ((M₀ + |C|) * (2 * G * N + 1)) / ε)
  refine ⟨max (max p₁ p₂) ((L + m.natAbs) * N + 1), fun p hp hpe a ha M _ hM => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  have hp0 : 0 < p := by omega
  have hB0 : 0 < B := Nat.succ_pos _
  obtain ⟨c, hc, hta⟩ := hC p hp1 hpe
  have hprim : ∀ s : (ZMod M)ˣ, IsPrimitiveRoot (a ^ (s : ZMod M).val) (2 * p) := fun s =>
    ha.pow_of_coprime _ ((ZMod.val_coe_unit_coprime s).coprime_dvd_right hM)
  have hexp : ∀ (k : ℤ) (s : (ZMod M)ˣ), (((a ^ (s : ZMod M).val) ^ k : ℂˣ) : ℂ) *
      (((a ^ (-m)) ^ (s : ZMod M).val : ℂˣ) : ℂ) =
      ((a ^ (k - m) : ℂˣ) : ℂ) ^ (s : ZMod M).val := fun k s => by
    rw [← Units.val_mul, ← Units.val_pow_eq_pow_val]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast (a ^ (-m)), ← zpow_natCast (a ^ (k - m)), ← zpow_mul,
      ← zpow_mul, ← zpow_mul, ← zpow_add]
    ring_nf
  set σ : Finset (Fin (2 * β) × ℤ) := univ ×ˢ Icc (-(R₀ * p : ℤ)) (R₀ * p : ℤ) with hσ
  have hcyc : ∀ b : ℂˣ, cyclicTerm β f p b = ∑ u ∈ σ, ((p : ℂ)⁻¹ * (f u.1 (u.2 / p) : ℂ)) *
      ((b ^ (2 * (β : ℤ) * u.2 + (u.1 : ℕ)) : ℂˣ) : ℂ) := fun b => by
    rw [cyclicTerm, mul_sum, hσ, sum_product]
    refine sum_congr rfl fun α _ => ?_
    rw [finsum_eq_sum_of_support_subset (s := Icc (-(R₀ * p : ℤ)) (R₀ * p : ℤ)), mul_sum]
    · exact sum_congr rfl fun n _ => by ring
    · intro n hn
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Units.ne_zero, false_or,
        Complex.ofReal_eq_zero] at hn
      have hle : |(n : ℝ) / p| ≤ Rb α := by
        by_contra hc'
        exact hn (hRb α _ (not_le.1 hc'))
      rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast hp0)] at hle
      have hRα : Rb α ≤ R₀ := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ α)
      have : |(n : ℝ)| ≤ ((R₀ * p : ℤ) : ℝ) := by
        push_cast
        exact hle.trans (by gcongr)
      rw [← Int.cast_abs, Int.cast_le] at this
      simpa [mem_Icc] using abs_le.1 this
  have hval : ∑ s : (ZMod M)ˣ, t p (a ^ (s : ZMod M).val) *
      (((a ^ (-m)) ^ (s : ZMod M).val : ℂˣ) : ℂ) =
      (∑ l ∈ P.coeff.support, (P.coeff l : ℂ) * conjugateSum M ((a ^ (l - m) : ℂˣ) : ℂ)) +
      (∑ u ∈ σ, ((p : ℂ)⁻¹ * (f u.1 (u.2 / p) : ℂ)) *
        conjugateSum M ((a ^ (2 * (β : ℤ) * u.2 + (u.1 : ℕ) - m) : ℂˣ) : ℂ)) +
      ∑ n : Fin (p + 1), (c n : ℂ) *
        conjugateSum M ((a ^ (((n : ℕ) : ℤ) - m) : ℂˣ) : ℂ) := by
    simp only [conjugateSum, mul_sum]
    rw [sum_comm, sum_comm (s := σ), sum_comm (s := (univ : Finset (Fin (p + 1)))),
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [hta _ (hprim s), bracketEval_eq_sum, hcyc, add_mul, add_mul, sum_mul, sum_mul, sum_mul]
    congr 1
    · congr 1
      · exact sum_congr rfl fun l _ => by rw [mul_assoc, hexp]
      · exact sum_congr rfl fun u _ => by rw [mul_assoc, hexp]
    · refine sum_congr rfl fun n _ => ?_
      rw [mul_assoc, ← Units.val_pow_eq_pow_val, ← zpow_natCast (a ^ (s : ZMod M).val), hexp]
  have hzero : conjugateSum M ((a ^ (m - m) : ℂˣ) : ℂ) = M.totient := by
    simp [conjugateSum, ZMod.card_units_eq_totient]
  have hP : ‖(∑ l ∈ P.coeff.support, (P.coeff l : ℂ) *
      conjugateSum M ((a ^ (l - m) : ℂˣ) : ℂ)) - (P.coeff m : ℂ) * M.totient‖ ≤
      M.totient * (A₀ * (P.coeff.support.card + 1) / B) := by
    have he : (∑ l ∈ P.coeff.support, (P.coeff l : ℂ) *
        conjugateSum M ((a ^ (l - m) : ℂˣ) : ℂ)) - (P.coeff m : ℂ) * M.totient =
        ∑ l ∈ P.coeff.support.erase m, (P.coeff l : ℂ) *
          conjugateSum M ((a ^ (l - m) : ℂˣ) : ℂ) := by
      by_cases hm : m ∈ P.coeff.support
      · rw [← add_sum_erase _ _ hm, hzero]; ring
      · rw [erase_eq_of_notMem hm, Finsupp.notMem_support_iff.1 hm]; simp
    rw [he]
    refine (norm_sum_le_of_le _ (n := fun _ => (M.totient : ℝ) * A₀ / B) fun l hl => ?_).trans ?_
    · rw [mem_erase] at hl
      have hpow : ((a ^ (l - m) : ℂˣ) : ℂ) ^ M = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast,
          (ha.pow_eq_one_iff_dvd M).2 hM, one_zpow, Units.val_one]
      have hb := (norm_conjugateSum_le hpow B).2 fun h => ?_
      · rw [norm_mul, mul_comm (M.totient : ℝ), mul_div_assoc, Complex.norm_intCast]
        refine mul_le_mul ?_ ((le_div_iff₀ (by positivity)).2 hb) (norm_nonneg _) (by positivity)
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Nat.cast_le]
        exact single_le_sum (f := fun l => (P.coeff l).natAbs) (fun _ _ => Nat.zero_le _) hl.2
      · rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← zpow_natCast, ← zpow_mul,
          ha.zpow_eq_one_iff_dvd] at h
        have hne : (l - m) * (N : ℤ) ≠ 0 :=
          mul_ne_zero (sub_ne_zero.2 hl.1) (by exact_mod_cast Nat.factorial_ne_zero _)
        have hlL : l.natAbs ≤ L :=
          single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hl.2
        have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hne) (Int.natAbs_dvd_natAbs.2 h)
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
        have h3 : (l - m).natAbs * N ≤ (L + m.natAbs) * N :=
          Nat.mul_le_mul_right N (by omega)
        omega
    · rw [sum_const, nsmul_eq_mul, mul_div_assoc, mul_left_comm, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm]
      gcongr
      have := card_erase_le (s := P.coeff.support) (a := m)
      exact_mod_cast (show (P.coeff.support.erase m).card ≤ P.coeff.support.card + 1 by omega)
  have hprof := norm_sum_conjugateSum_le hp0 ha hM σ
    (fun u => 2 * (β : ℤ) * u.2 + (u.1 : ℕ) - m) ?_ G ?_
    (fun u => (p : ℂ)⁻¹ * (f u.1 (u.2 / p) : ℂ)) (W := (M₀ : ℝ) / p) (by positivity) ?_ hB0
  · have herr := norm_sum_conjugateSum_le hp0 ha hM (univ : Finset (Fin (p + 1)))
      (fun n => ((n : ℕ) : ℤ) - m) (fun x _ y _ h => Fin.ext (by simp only at h; omega)) G
          (fun n _ => ?_)
      (fun n => (c n : ℂ)) (W := |C| / p) (by positivity) (fun n _ => ?_) hB0
    · rw [hval, add_assoc, add_sub_right_comm]
      refine (norm_add_le _ _).trans
        ((add_le_add hP ((norm_add_le _ _).trans (add_le_add hprof herr))).trans ?_)
      have hσc : (σ.card : ℝ) ≤ (2 * β * (2 * R₀ + 1)) * p := by
        rw [hσ, card_product, card_univ, Fintype.card_fin, Int.card_Icc,
          show (R₀ * p : ℤ) + 1 - -(R₀ * p : ℤ) = ((2 * R₀ * p + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
        push_cast
        nlinarith [show (1 : ℝ) ≤ p by exact_mod_cast hp0, Nat.cast_nonneg (α := ℝ) β]
      have hpc : ((univ : Finset (Fin (p + 1))).card : ℝ) ≤ 2 * p := by
        simp only [card_univ, Fintype.card_fin]
        exact_mod_cast (show p + 1 ≤ 2 * p by omega)
      have hBE : E / B ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hB'
        rw [hBdef]
        push_cast
        nlinarith
      have hpE : (M₀ + |C|) * (2 * G * N + 1) / (p : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hp₂
        have : (p₂ : ℝ) ≤ p := by exact_mod_cast hp2
        nlinarith
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
      have hB'' : (0 : ℝ) < B := by exact_mod_cast hB0
      calc _ ≤ (M.totient : ℝ) * (A₀ * (P.coeff.support.card + 1) / B) +
            ((M.totient : ℝ) * (M₀ / p) * ((2 * G * N + 1 : ℕ) + 2 * β * (2 * R₀ + 1) * p / B) +
              (M.totient : ℝ) * (|C| / p) * ((2 * G * N + 1 : ℕ) + 2 * p / B)) := by
              gcongr
        _ = (M.totient : ℝ) * (E / B + (M₀ + |C|) * (2 * G * N + 1) / p) := by
              push_cast
              simp only [E]
              field_simp
              ring
        _ ≤ (M.totient : ℝ) * ε := by gcongr; linarith
        _ = ε * M.totient := mul_comm _ _
    · rw [abs_le]
      have := n.2
      have hG : ((m.natAbs : ℤ) + 2) * p ≤ (G : ℤ) * p :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have hmp : (m.natAbs : ℤ) * 1 ≤ m.natAbs * p :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      rw [add_mul] at hG
      constructor <;> omega
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hc n).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
  · intro x hx y hy hxy
    have h1 : ((x.1 : ℕ) : ℤ) < 2 * (β : ℤ) := by exact_mod_cast x.1.2
    have h2 : ((y.1 : ℕ) : ℤ) < 2 * (β : ℤ) := by exact_mod_cast y.1.2
    have hmm : 2 * (β : ℤ) * x.2 + (x.1 : ℕ) = 2 * (β : ℤ) * y.2 + (y.1 : ℕ) := by
      simp only at hxy; linarith
    have e := congrArg (· % (2 * (β : ℤ))) hmm
    simp only [Int.mul_add_emod_self_left] at e
    rw [Int.emod_eq_of_lt (by positivity) h1, Int.emod_eq_of_lt (by positivity) h2] at e
    exact Prod.ext (Fin.ext (by exact_mod_cast e))
      (mul_left_cancel₀ (show 2 * (β : ℤ) ≠ 0 by omega) (by linarith))
  · intro u hu
    simp only [hσ, mem_product, mem_univ, true_and, mem_Icc] at hu
    have h1 : ((u.1 : ℕ) : ℤ) < 2 * (β : ℤ) := by exact_mod_cast u.1.2
    have h2 : -(m.natAbs : ℤ) ≤ m ∧ m ≤ m.natAbs := ⟨by omega, by omega⟩
    have hG : (G : ℤ) = 2 * β * R₀ + 2 * β + L + m.natAbs + 2 := by simp [G]
    have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp0
    rw [abs_le]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left hu.1 (show (0 : ℤ) ≤ 2 * β by positivity),
        mul_le_mul_of_nonneg_left hu.2 (show (0 : ℤ) ≤ 2 * β by positivity),
        Nat.cast_nonneg (α := ℤ) L]
  · intro u _
    rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv (M₀ : ℝ), mul_comm (M₀ : ℝ)]
    refine mul_le_mul le_rfl ((hMb _ _).trans ?_) (abs_nonneg _) (inv_nonneg.2 p.cast_nonneg)
    exact_mod_cast single_le_sum (f := Mb) (fun _ _ => Nat.zero_le _) (mem_univ u.1)

end CatLib.CyclicExpansion
