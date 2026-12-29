/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:57:17 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticConductorPairs
public import CatLib.NumberTheory.QuadraticNormObstruction

/-! # Two conjugate pairs in the signed character algebra

The root and unit coordinates from the rank-four conductor argument
also apply in rank five. Here the complementary rational character
accounts for a further term in the mass identity. This file isolates
the numerical consequences of S. Palcoux, *Grothendieck rings of rank
5*, §6.2, from the category and its Galois action.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open RankFour.QuadraticConductor
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false


/-- Difference of reciprocal Perron dimensions, with the two embeddings
ordered by decreasing pivotal dimension. -/
def positiveGap {c : ℕ} (E A : ConjugatePair c) : ℝ :=
  A.hi / E.lo - A.lo / E.hi

/-- Arithmetic forced by a strict deficit in the quadratic case.
Here `E`, `H` are the two signed codegree pairs, `A` the pair of
dimension ratios, and `g` the rational signed codegree. -/
structure QuadraticData (c : ℕ) where
  disc : DiscriminantRange c
  g : ℕ
  large : 3 ≤ g
  E : ConjugatePair c
  H : ConjugatePair c
  A : ConjugatePair c
  deficit : A.lo < 1
  mass : E.mass + H.mass = 1 - 1 / g
  trH : c ∣ H.trace
  divides : H.norm ≤ E.norm
  rational : E.hi = E.lo → ∃ n : ℕ, E.hi = (n : ℝ) ∧ g ∣ n
  eUnit : E.hi ≠ E.lo → ∃ u v : ℕ, (u : ℝ) = E.hi/E.lo + E.lo/E.hi ∧
    3 ≤ u ∧ 0 < v ∧ u^2 = 4+c*v^2
  U : ℕ
  V : ℕ
  hUnit : (U : ℝ) = H.hi/H.lo + H.lo/H.hi
  trace : 3 ≤ U
  coeff : 0 < V
  pell : U^2 = 4+c*V^2
  short : ShortFunctional c U V
  combined : 2 * positiveGap E A ^ 2 + E.gap ^ 2 + H.gap ^ 2 ≤ 4 / c
  ordinary : positiveGap E A ^ 2 ≤ (c.gcd 4 : ℝ) / c
  signed : E.gap ^ 2 + H.gap ^ 2 ≤ (c.gcd 4 : ℝ) / c
  det : ∃ n : ℕ, n ^ 2 = g * E.norm * H.norm
  norm : ∃ a b z : ℕ, 0 < z ∧ a ^ 2 = c * b ^ 2 + g * z ^ 2
  scaled (m : ℕ) : E.hi = E.lo → H.norm = m ^ 2 → g ∣ m →
    ∃ k : ℕ, 2 ≤ k ∧ (m : ℝ) * (1 - 1/g - A.trace/E.hi) = k

namespace QuadraticData
variable {c : ℕ} (d : QuadraticData c)

theorem mass_pos (P : ConjugatePair c) : 0 < P.mass :=
  add_pos (one_div_pos.mpr P.lower_pos) (one_div_pos.mpr P.hi_pos)

theorem trace_sum (P : ConjugatePair c) : P.hi + P.lo = (P.trace : ℝ) := by
  unfold ConjugatePair.hi ConjugatePair.lo upperRoot lowerRoot
  ring

theorem difference (P : ConjugatePair c) : P.hi - P.lo = (P.coeff : ℝ) * Real.sqrt c := by
  unfold ConjugatePair.hi ConjugatePair.lo upperRoot lowerRoot
  ring

theorem trace_sq (P : ConjugatePair c) {n : ℕ}
    (unit : (n : ℝ) = P.hi / P.lo + P.lo / P.hi) :
    P.trace ^ 2 = (n + 2) * P.norm := by
  have t : (P.trace : ℝ) ^ 2 = ((n : ℝ) + 2) * P.norm := by
    rw [← trace_sum,← P.product,unit]
    field_simp [P.lower_pos.ne',P.hi_pos.ne']
    ring
  exact_mod_cast t

theorem weight_mono {n k : ℕ} (h : k ≤ n) :
    ((k : ℝ) - 2)/(k + 2) ≤ ((n : ℝ) - 2)/(n + 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show (k:ℝ) ≤ n by exact_mod_cast h]

theorem sq_gap (h : d.E.hi ≠ d.E.lo) :
    d.E.mass ^ 2 / 5 ≤ d.E.gap ^ 2 ∧ (c = 8 → d.E.mass ^ 2 / 2 ≤ d.E.gap ^ 2) := by
  obtain ⟨u,v,t,lo,_,eq⟩ := d.eUnit h
  rw [d.E.gap_sq_weight t]
  constructor
  · have b := weight_mono lo
    norm_num at b
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg d.E.mass)]
  intro eight
  have lo' : 6 ≤ u := by
    have mod8 := congrArg (· % 8) eq
    rw [eight,Nat.add_mul_mod_self_left] at mod8
    by_contra! bad
    interval_cases u <;> norm_num at mod8
  have b := weight_mono lo'
  norm_num at b
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg d.E.mass)]

theorem a_trace : 3 ≤ d.A.trace ∧ 0 < d.A.coeff := by
  have p : 1 ≤ d.A.hi * d.A.lo := by rw [d.A.product]; exact_mod_cast d.A.norm_pos
  have order : 1 < d.A.hi := by nlinarith [d.A.lower_pos,d.deficit]
  have coeff : d.A.coeff ≠ 0 := by
    intro z
    have h := difference d.A
    rw [z,Nat.cast_zero,zero_mul] at h
    linarith [d.deficit]
  have a : 2 < (d.A.trace : ℝ) := by
    rw [← trace_sum]
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr order) (sub_neg.mpr d.deficit)]
  exact ⟨by exact_mod_cast a,Nat.pos_of_ne_zero coeff⟩

theorem gap_bound :
    d.E.mass * Real.sqrt c + d.E.gap * d.A.trace ≤ 2 * positiveGap d.E d.A := by
  have h : 1 ≤ (d.A.coeff : ℝ) := by exact_mod_cast d.a_trace.2
  have a : Real.sqrt c ≤ d.A.hi - d.A.lo := by
    rw [difference]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) h
  refine (add_le_add_left (mul_le_mul_of_nonneg_left a (mass_pos d.E).le) _).trans_eq ?_
  rw [← trace_sum]
  unfold positiveGap ConjugatePair.mass ConjugatePair.gap
  ring


theorem gap_nonneg : 0 ≤ positiveGap d.E d.A := by
  have t := add_nonneg (mul_nonneg (mass_pos d.E).le (Real.sqrt_nonneg c))
    (mul_nonneg d.E.gap_nonneg (Nat.cast_nonneg d.A.trace))
  linarith only [t,d.gap_bound]

theorem gap_square : c * d.E.mass^2 ≤ 4 * positiveGap d.E d.A ^ 2 := by
  have h : d.E.mass * Real.sqrt c ≤ 2 * positiveGap d.E d.A :=
    le_trans (le_add_of_nonneg_right
      (mul_nonneg d.E.gap_nonneg (Nat.cast_nonneg d.A.trace))) d.gap_bound
  have r := pow_le_pow_left₀ (mul_nonneg (mass_pos d.E).le (Real.sqrt_nonneg c)) h 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at r
  linarith only [r]

theorem h_weight {w : ℝ} (le : w ≤ ((d.U:ℝ) - 2) / (d.U + 2)) :
    w * d.H.mass^2 ≤ d.H.gap^2 := by
  rw [d.H.gap_sq_weight d.hUnit]
  exact mul_le_mul_of_nonneg_right le (sq_nonneg _)

theorem h_weight_of_trace {n : ℕ} {w : ℝ} (lo : n ≤ d.U)
    (le : w ≤ ((n:ℝ) - 2) / (n + 2)) : w * d.H.mass^2 ≤ d.H.gap^2 :=
  d.h_weight (le.trans (weight_mono lo))

theorem total_le {n : ℕ} (np : 0 < n) (hn : n ≤ d.g) :
    1 - 1/(n:ℝ) ≤ d.E.mass + d.H.mass := by
  rw [d.mass]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by exact_mod_cast np)
    (by exact_mod_cast hn)) _

theorem total_two_thirds : (2:ℝ)/3 ≤ d.E.mass + d.H.mass := by
  have h := d.total_le (by decide : 0 < 3) d.large
  norm_num at h
  linarith only [h]

open QuadraticCharacter

/-- The discriminant obstruction at three for discriminants 5, 8 and 12. -/
theorem four_le (small : c = 5 ∨ c = 8 ∨ c = 12) : 4 ≤ d.g := by
  obtain ⟨a,b,z,pos,norm⟩ := d.norm
  by_contra! bad
  have three : d.g = 3 := by have := d.large; omega
  rw [three] at norm
  rcases small with eq|eq|eq <;> rw [eq] at norm
  · exact norm_inert Nat.prime_three (by decide +kernel) pos norm
  · exact norm_inert Nat.prime_three (by decide +kernel) pos norm
  · exact norm_ramified (c := 4) Nat.prime_three (by decide +kernel) pos norm

theorem not_five (eight : c = 8) : d.g ≠ 5 := by
  obtain ⟨a,b,z,pos,norm⟩ := d.norm
  intro eq
  rw [eq,eight] at norm
  exact norm_inert (by decide : Nat.Prime 5) (by decide +kernel) pos norm

theorem e_norm (same : d.E.hi = d.E.lo) : (d.E.norm : ℝ) = d.E.hi ^ 2 := by
  rw [← d.E.product,← same,sq]

theorem e_mass (same : d.E.hi = d.E.lo) : d.E.mass * d.E.hi = 2 := by
  unfold ConjugatePair.mass
  rw [← same]
  field_simp [d.E.hi_pos.ne']
  ring

theorem h_ratio : d.H.mass^2 * d.H.norm = (d.U:ℝ) + 2 := by
  have h : (d.H.trace:ℝ)^2 = ((d.U:ℝ)+2) * d.H.norm := by
    exact_mod_cast trace_sq d.H d.hUnit
  rw [← d.H.mass_norm,mul_pow] at h
  exact mul_right_cancel₀ (by exact_mod_cast d.H.norm_pos.ne' : (d.H.norm : ℝ) ≠ 0)
    (by linear_combination h)

theorem e_ratio_bound (same : d.E.hi = d.E.lo) :
    (d.U:ℝ) + 2 ≤ (d.H.mass * d.E.hi) ^ 2 := by
  rw [← d.h_ratio,mul_pow,← d.e_norm same]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast d.divides) (sq_nonneg _)

/-- Quadratic lower envelope after eliminating the two masses. -/
theorem cutoff {a b z : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b) (zp : 0 ≤ z)
    (lower : z ≤ d.E.mass + d.H.mass)
    (pe : a * d.E.mass ^ 2 ≤ 2 * positiveGap d.E d.A ^ 2)
    (ph : b * d.H.mass ^ 2 ≤ d.H.gap ^ 2) :
    a*b*z^2 ≤ (a+b)*(4/c) := by
  have s : a * d.E.mass ^ 2 + b * d.H.mass ^ 2 ≤ 4/c := by
    linarith only [pe,ph,d.combined,sq_nonneg d.E.gap]
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp lower 2) (mul_nonneg ap bp)
  exact t.trans ((show a*b*(d.E.mass + d.H.mass)^2 ≤
      (a+b)*(a*d.E.mass^2+b*d.H.mass^2) by
    nlinarith only [sq_nonneg (a*d.E.mass-b*d.H.mass)]).trans
    (mul_le_mul_of_nonneg_left s (add_nonneg ap bp)))

end QuadraticData
end CatLib.RankFive
