/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:50:14 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuartic.Search
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Three pairings of a real quartic orbit

The three sums of products of opposite roots encode the three ordinary
Fourier estimates in the proof of the quartic obstruction. Eliminating
the trace of the roots leaves one square root with two possible signs.
This gives the complete reduction to the bounded integer search.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.PerfectQuartic

/-- The Fourier contrast at a partition into two pairs. -/
def contrast (a b c d : ℝ) : ℝ := a⁻¹ + c⁻¹ - (b⁻¹ + d⁻¹)

variable {a b c d : ℝ}

private theorem contrast_square (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    contrast a b c d ^ 2 * (a*b*c*d) + 4*((a+c)*(b+d)) =
      (a⁻¹+b⁻¹+c⁻¹+d⁻¹)^2 * (a*b*c*d) := by
  unfold contrast
  field_simp
  ring

private theorem contrast_trace (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ((a*c+b*d)^2-4*(a*b*c*d)) * contrast a b c d ^ 2 =
      (2*(a+b+c+d) - (a⁻¹+b⁻¹+c⁻¹+d⁻¹)*(a*c+b*d))^2 := by
  unfold contrast
  field_simp
  ring

private theorem resolvent (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ((a*b+c*d)-(a*d+b*c))^2 + 2*(2*(a+b+c+d)) * (a⁻¹+b⁻¹+c⁻¹+d⁻¹) * (a*b*c*d) =
      ((a+c)*(b+d))^2 + 16*(a*b*c*d) + 4*(a*c+b*d)*((a+c)*(b+d)) := by
  field_simp
  ring

private theorem pairings_separate (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    0 < ((a*b+c*d)-(a*d+b*c))^2 ∧
      ((a*b+c*d)-(a*d+b*c))^2 + 4*(a*c+b*d)*((a+c)*(b+d)) ≠
        4*(a*c+b*d)^2 + ((a+c)*(b+d))^2 := by
  constructor
  · apply sq_pos_of_ne_zero
    rw [show a*b+c*d-(a*d+b*c) = (a-c)*(b-d) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr ac) (sub_ne_zero.mpr bd)
  · rw [← sub_ne_zero]
    convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ad))
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr bc) (sub_ne_zero.mpr cd))
        (show (4 : ℝ) ≠ 0 by norm_num)) using 1
    ring

private theorem other_contrasts (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    contrast a c b d ^ 2 * (a*b*c*d) + (4*(a*c+b*d)+2*((a+c)*(b+d))) =
      (a⁻¹+b⁻¹+c⁻¹+d⁻¹)^2 * (a*b*c*d) + 2*((a*b+c*d)-(a*d+b*c)) ∧
    contrast a b d c ^ 2 * (a*b*c*d) + (4*(a*c+b*d)+2*((a+c)*(b+d))) =
      (a⁻¹+b⁻¹+c⁻¹+d⁻¹)^2 * (a*b*c*d) - 2*((a*b+c*d)-(a*d+b*c)) := by
  constructor
  · linear_combination contrast_square ha hc hb hd
  · linear_combination contrast_square ha hb hd hc

private theorem square_difference (x y z : ℕ) (h : (z : ℝ) = ((x : ℝ)-y)^2) :
    ∃ r : ℕ, z = r^2 ∧ (x = y+r ∨ x = y-r) := by
  rcases Nat.le_total x y with le | le
  · refine ⟨y-x, ?_, .inr (by omega)⟩
    suffices (z : ℝ) = ((↑(y-x : ℕ)) : ℝ)^2 by exact_mod_cast this
    rw [Nat.cast_sub le, h]
    ring
  · refine ⟨x-y, ?_, .inl (by omega)⟩
    suffices (z : ℝ) = ((↑(x-y : ℕ)) : ℝ)^2 by exact_mod_cast this
    rw [Nat.cast_sub le, h]

private theorem weak_bound {x y z F M E T : ℝ} (hm : 0 < M)
    (h : x*M + T = E*M + 2*z) (h' : y*M + T = E*M - 2*z)
    (px : 0 ≤ x) (py : 0 ≤ y) (hx : 5*x ≤ F) (hy : 5*y ≤ F) :
    T ≤ E*M ∧ 5*E*M ≤ F*M + 5*T ∧ 100*z^2 ≤ (F*M + 5*T - 5*E*M)^2 := by
  have lo := sub_nonneg.mpr (show (-10)*z ≤ F*M + 5*T - 5*E*M from by
    linarith only [h', mul_le_mul_of_nonneg_right hy hm.le])
  have hi := sub_nonneg.mpr (show 10*z ≤ F*M + 5*T - 5*E*M from by
    linarith only [h, mul_le_mul_of_nonneg_right hx hm.le])
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h, h', mul_nonneg px hm.le, mul_nonneg py hm.le]
  · linarith only [lo, hi]
  · linarith only [mul_nonneg lo hi]

private theorem trace_roots {p f m v J A : ℕ} {z : ℝ}
    (low : 4 ≤ p) (bv : 4*v ≤ (f-1)^2*m)
    (hp : (J : ℝ)^2 = m*p)
    (hz : z^2*m + 4*v = (↑(f-1 : ℕ) : ℝ)^2*m)
    (trace : ((J : ℝ)^2 - 4*m)*z^2 = (2*A - (↑(f-1 : ℕ) : ℝ)*J)^2) :
    ∃ b : ℕ, (p-4)*((f-1)^2*m - 4*v) = b^2 ∧
      (2*A = (f-1)*J+b ∨ 2*A = (f-1)*J-b) := by
  apply square_difference
  rw [Nat.cast_mul, Nat.cast_sub low, Nat.cast_sub bv]
  simp only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow]
  rw [← hz, add_sub_cancel_right, ← trace, hp]
  ring

/-- Four distinct positive real roots with reciprocal sum `f-1` cannot
have the requisite integral pairings, residue classes, and Fourier bounds. -/
theorem pairings_impossible (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {f m A J v p q : ℕ} (four : 4 ≤ f)
    (sum : (↑(f-1 : ℕ) : ℝ) = a⁻¹+b⁻¹+c⁻¹+d⁻¹)
    (prod : (m : ℝ) = a*b*c*d) (norm : m*f^4 ≤ Search.cap f)
    (trace : (A : ℝ) = a+b+c+d) (pair : (J : ℝ) = a*c+b*d)
    (cross : (v : ℝ) = (a+c)*(b+d))
    (pj : (J : ℝ)^2 = m*p) (qv : (v : ℝ)^2 = m*q)
    (mr : m % f = 256 % f) (pr : p % f = 4 % f) (qr : q % f = 16 % f)
    (i₂ : 5 * contrast a b c d ^ 2 ≤ (f : ℝ)^2)
    (i₁ : 5 * contrast a c b d ^ 2 ≤ (f : ℝ)^2)
    (i₃ : 5 * contrast a b d c ^ 2 ≤ (f : ℝ)^2)
    (either : (∃ P Q : ℕ, (P : ℝ) = a*b+c*d ∧ (Q : ℝ) = a*d+b*c) ∨
      15 * (contrast a c b d ^ 2 + contrast a b d c ^ 2) ≤ 2*(f : ℝ)^2) : False := by
  have pm : 0 < (m : ℝ) := prod.symm ▸ mul_pos (mul_pos (mul_pos ha hb) hc) hd
  have low : 4 ≤ p := by
    suffices (4 : ℝ) ≤ p by exact_mod_cast this
    apply le_of_mul_le_mul_left _ pm
    rw [← pj, pair, prod]
    linarith only [sq_nonneg (a*c-b*d)]
  have hz := contrast_square ha hb hc hd
  have ht := contrast_trace ha hb hc hd
  have ⟨hx, hy⟩ := other_contrasts ha hb hc hd
  have delt := resolvent ha hb hc hd
  have ⟨dp, sep⟩ := pairings_separate ab ac ad bc bd cd
  rw [← prod, ← cross, ← sum] at hz
  rw [← prod, ← pair, ← trace, ← sum] at ht
  rw [← prod, ← cross, ← pair, ← sum] at hx hy
  rw [← prod, ← cross, ← pair, ← trace, ← sum] at delt
  rw [← cross, ← pair] at sep
  have bv : 4*v ≤ (f-1)^2*m := by
    have h := (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) pm.le)).trans_eq hz
    exact_mod_cast h
  have ⟨bj, bl, weak⟩ := weak_bound pm hx hy (sq_nonneg _) (sq_nonneg _) i₁ i₃
  let δ := v^2 + 16*m + 4*J*v - 2*(2*A)*(f-1)*m
  have hδ : (δ : ℝ) = ((a*b+c*d)-(a*d+b*c))^2 := by
    have le := (le_add_of_nonneg_left dp.le).trans_eq delt
    unfold δ
    rw [Nat.cast_sub (by exact_mod_cast le)]
    simp only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
    rw [← delt, add_sub_cancel_right]
  rw [← hδ] at dp sep delt weak
  apply Search.Bounds.impossible (f := f) (m := m) (J := J) (v := v) (δ := δ)
    (A₂ := 2*A) (p := p) (q := q)
  refine ⟨four, by exact_mod_cast pm, norm, mr, ?_, ?_, by exact_mod_cast bj, bv,
    by exact_mod_cast pj, by exact_mod_cast qv, pr, qr, low, ?_,
    trace_roots low bv pj hz ht, by exact_mod_cast delt, by exact_mod_cast dp.ne',
    by exact_mod_cast sep, ?_, ?_⟩
  · have h : 0 < (J : ℝ) := by rw [pair]; positivity
    exact_mod_cast h
  · have h : 0 < (v : ℝ) := by rw [cross]; positivity
    exact_mod_cast h
  · have h : 5*(↑((f-1)^2*m-4*v : ℕ) : ℝ) ≤ (f : ℝ)^2*m := by
      rw [Nat.cast_sub bv]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith only [hz, mul_le_mul_of_nonneg_right i₂ pm.le]
    exact_mod_cast h
  · have h : 100*(δ : ℝ) ≤
        (↑(f^2*m + 5*(4*J+2*v) - 5*(f-1)^2*m : ℕ) : ℝ)^2 := by
      have b : 5*(f-1)^2*m ≤ f^2*m+5*(4*J+2*v) := by exact_mod_cast bl
      rw [Nat.cast_sub b]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
      exact weak
    exact_mod_cast h
  · rcases either with ⟨P, Q, eP, eQ⟩ | e
    · rw [← eP, ← eQ] at hδ
      obtain ⟨r, hr, -⟩ := square_difference _ _ _ hδ
      exact .inl ⟨r, hr⟩
    · right
      have h : 15*(↑(f-1 : ℕ) : ℝ)^2*m ≤ (f : ℝ)^2*m + 15*(4*J+2*v) := by
        linarith only [hx, hy, mul_le_mul_of_nonneg_right e pm.le]
      exact_mod_cast h

end CatLib.RankFive.PerfectQuartic
