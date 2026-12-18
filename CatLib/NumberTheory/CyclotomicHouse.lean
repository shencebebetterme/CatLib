/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:31:27 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicMoments
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.WellFoundedSet

/-! # Well-ordering of the squares of houses of cyclotomic integers

A decreasing sequence would have bounded length. On a fixed-length
subsequence selected by an ultrafilter, choose one index preserving all
constant ratios of monomials. Its house is bounded by every eventual upper
bound. Indeed the number of terms in the multinomial expansion grows only
polynomially, while a strict gap would lead to exponential growth.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology
open scoped Classical
set_option maxHeartbeats 900000

private theorem remove_polynomial {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ C) (k : ℕ)
    (h : ∀ d : ℕ, a ^ d ≤ (d + 1 : ℝ) ^ k * (C * b ^ d)) : a ≤ b := by
  by_contra! bad
  have pos := hb.trans_lt bad
  have limit := (tendsto_pow_const_mul_const_pow_of_lt_one k (div_nonneg hb ha)
    ((div_lt_one pos).mpr bad)).const_mul (2 ^ k * C)
  rw [mul_zero] at limit
  obtain ⟨d, hd, lt⟩ := ((eventually_ge_atTop 1).and (limit.eventually (gt_mem_nhds zero_lt_one))).exists
  have big : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have le := (h d).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ d + 1) (by linarith : (d : ℝ) + 1 ≤ 2 * d) k)
    (by positivity))
  change 2 ^ k * C * ((d : ℝ) ^ k * (b / a) ^ d) < 1 at lt
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (pow_pos pos _)] at lt
  rw [mul_pow] at le
  linarith

variable {ι : Type} [Fintype ι] (U : Ultrafilter ℕ) (u : ℕ → ι → ℂ)

/-- The house at a specialization preserving all stabilized monomial
relations is controlled by eventual bounds on every fixed moment.
The constant in front of the exponential need not be one. -/
theorem upper_of_moments (root : ∀ n i, IsOfFinOrder (u n i))
    (k : ℕ) (ne : ∀ n i, u n i ≠ 0) (stable : relations U u ne ≤ atPoint U u ne k)
    {b : ℝ} (hb : 0 ≤ b) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ d : ℕ, ∀ᶠ n in U, ∀ {N : ℕ} (A : Sample N), (∑ i, u n i) ∈ R N →
      A.mass ((∑ i, u n i) ^ d) ≤ (C * b ^ d) ^ 2) :
    ∀ τ : Aut, ‖τ (∑ i, u k i)‖ ≤ b := by
  intro τ
  let D := fun n => ∏ i, orderOf (u n i)
  have pos (n) : 0 < D n := prod_pos fun i _ => (root n i).orderOf_pos
  have order (n i) : u n i ^ D n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_prod_of_mem _ (mem_univ i))
  let A (n) := Classical.choice (sample (pos n))
  apply remove_polynomial (norm_nonneg _) hb (mul_nonneg (Nat.cast_nonneg (A k).size) hc) (Fintype.card ι)
  intro d
  let s := piAntidiag (univ : Finset ι) d
  let c := Nat.multinomial (univ : Finset ι)
  have eq (n) : (∑ i, u n i) ^ d = ∑ a ∈ s, (c a : ℂ) * power (u n) a :=
    sum_pow_eq_sum_piAntidiag univ (u n) d
  rw [← norm_pow, ← map_pow, eq]
  refine (sum_bound U A (fun n => power (u n)) (fun n => power_root (order n)) k τ
    (stable_ratio U u ne k stable) s c (C * b ^ d) (by positivity) ?_).trans ?_
  · filter_upwards [bound d] with n hn
    rw [← eq]
    exact hn (A n) (Subalgebra.sum_mem _ fun i _ => root_mem (order n i))
  rw [mul_assoc ((A k).size : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_bound (ι := ι) d) (by positivity)

theorem fixed_length {z : ℕ → ℂ} {L : ℕ} (h : ∀ n, Short L (z n)) :
    ∃ l : ℕ, ∃ v : ℕ → Fin l → ℂ, (∀ n i, IsOfFinOrder (v n i)) ∧
      ∀ᶠ n in U, z n = ∑ i, v n i := by
  have e : ∀ᶠ n in U, ∃ l : Fin (L + 1), ∃ v : Fin l.val → ℂ,
      (∀ i, IsOfFinOrder (v i)) ∧ z n = ∑ i, v i := by
    apply Eventually.of_forall
    intro n
    obtain ⟨J, f, w, le, root, eq⟩ := h n
    let a := (Fintype.equivFin J).symm
    exact ⟨⟨_, Nat.lt_succ_of_le le⟩, fun i => w (a i), fun i => root _,
      eq.trans (Equiv.sum_comp a w).symm⟩
  obtain ⟨l, hl⟩ := Ultrafilter.eventually_exists_iff.mp e
  let P (n : ℕ) := ∃ v : Fin l.val → ℂ, (∀ i, IsOfFinOrder (v i)) ∧ z n = ∑ i, v i
  let v (n) := if h : P n then h.choose else fun _ => (1 : ℂ)
  refine ⟨l.val, v, fun n i => ?_, ?_⟩
  · unfold v
    split
    · exact (‹P n›.choose_spec.1 i)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, one_pow _⟩
  filter_upwards [hl] with n hn
  rw [show v n = hn.choose from dite_eq_left hn]
  exact hn.choose_spec.2

/-- Well-ordering for the squared maximum of the norms of the rational
conjugates. No fixed cyclotomic field or bound on the degree is needed. -/
theorem squares_isWF :
    Set.IsWF {r : ℝ | ∃ z : ℂ, IsCyclotomicInteger z ∧ ∃ h : ℝ,
      IsGreatest (Set.range fun σ : Aut => ‖σ z‖) h ∧ r = h ^ 2} := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f dec hf
  choose z hz h greatest eq using hf
  have pos (n) : 0 ≤ h n := (norm_nonneg _).trans ((greatest n).2 ⟨AlgEquiv.refl, rfl⟩)
  have strict : StrictAnti h := by
    intro i j hij
    have lt := dec hij
    rw [eq i, eq j] at lt
    exact lt_of_not_ge fun le => lt.not_ge (pow_le_pow_left₀ (pos i) le 2)
  obtain ⟨L, H⟩ := bounded_length (h 0)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨l, v, root, sum⟩ := fixed_length U (z := z) (L := L) (fun n =>
    H _ (hz n) (fun σ => ((greatest n).2 ⟨σ, rfl⟩).trans (strict.antitone (Nat.zero_le _))))
  have ne (n i) : v n i ≠ 0 := by
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (root n i)
    intro zero
    rw [zero, zero_pow hm.ne'] at e
    exact zero_ne_one e
  obtain ⟨k, stable, ek⟩ := ((stabilize U v ne).and sum).exists
  obtain ⟨τ, eτ⟩ := (greatest k).1
  have later : ∀ᶠ n in U, k + 1 ≤ n := (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  have small : ∀ᶠ n in U, ∀ σ : Aut, ‖σ (∑ i, v n i)‖ ≤ h (k + 1) := by
    filter_upwards [sum, later] with n hn le
    intro σ
    rw [← hn]
    exact ((greatest n).2 ⟨σ, rfl⟩).trans (strict.antitone le)
  apply (strict (Nat.lt_succ_self k)).not_ge
  rw [← eτ, ek]
  refine upper_of_moments U v root k ne stable (pos _) zero_le_one ?_ τ
  intro d
  filter_upwards [small] with n hn N A _
  rw [one_mul]
  apply A.mass_le
  intro σ
  rw [map_pow, norm_pow]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (hn σ) d) 2

end CatLib.CyclotomicMean
