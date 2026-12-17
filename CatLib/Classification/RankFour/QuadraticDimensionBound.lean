/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:40:29 +08:00
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Quadratic dimension bound at nonunit norm

The numerical comparison of §7.3 of the rank-four paper. Its inputs are the
reciprocal codegrees, the two induction moment bounds (7.9), and the norm and
trace constraints on the quotient of the signed and ordinary dimensions.
-/

@[expose] public section
namespace CatLib.RankFour

/-- Contribution of a complementary pair with given total reciprocal mass. -/
def pairMoment (p : ℝ) : ℝ := p^2 + (1-p)^2

private theorem sqrt_ratio_le {E e R : ℝ} (hE : 1 ≤ E) (hee : e ≤ E)
    (hr : 0 ≤ R) (hR : 3 ≤ R^2*e) : Real.sqrt (3*(E-1))/E ≤ R := by
  have pos : 0 < E := by linarith only [hE]
  apply (div_le_iff₀ pos).mpr
  have bound : 3*E ≤ (R*E)^2 := by
    calc
      _ ≤ (R^2 * E)*E := mul_le_mul_of_nonneg_right
        (hR.trans (mul_le_mul_of_nonneg_left hee (sq_nonneg R))) pos.le
      _ = _ := by ring
  exact (Real.sqrt_le_iff).mpr ⟨mul_nonneg hr pos.le, by linarith only [bound]⟩

theorem square_lower (a p : ℝ) :
    (1-2*a)/(3+4*a^2) ≤ p^2+(1-p)^2/2 + pairMoment (a*p)-1 := by
  apply (div_le_iff₀ (by positivity : 0 < 3+4*a^2)).mpr
  unfold pairMoment
  nlinarith only [sq_nonneg (4*a^2*p-2*a+3*p-1)]

theorem decreasing_quotient {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    (1-2*b)/(3+4*b^2) ≤ (1-2*a)/(3+4*a^2) := by
  calc
    _ ≤ (1-2*b)/(3+4*a^2) := div_le_div_of_nonneg_left (by linarith only [hb]) (by positivity)
      (by nlinarith only [sq_le_sq' (by linarith only [ha, hab] : -b ≤ a) hab])
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hab]) (by positivity)

/-- The four large-E intervals in the proof of Lemma 7.10. -/
private theorem normRatio_intervals (a E : ℝ) (ha : 0 ≤ a) (hsmall : a ≤ 3/10)
    (hE : 60 ≤ E) (haE : a ≤ E/2000) :
    3/E + Real.sqrt (3*(E-1))/E < (1-2*a)/(3+4*a^2) - 23/1000 := by
  have crop (e b R : ℝ) (he : 0 < e) (hee : e ≤ E) (hab : a ≤ b) (hb : b ≤ 3/10)
      (hr : 0 ≤ R) (hR : 3 ≤ R^2*e)
      (check : 3/e + R < (1-2*b)/(3+4*b^2) - 23/1000) :
      3/E + Real.sqrt (3*(E-1))/E < (1-2*a)/(3+4*a^2) - 23/1000 := by
    have hs := sqrt_ratio_le (by linarith only [hE] : 1 ≤ E) hee hr hR
    have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) he hee
    linarith only [check, hs, hi, decreasing_quotient ha hab (hb.trans (by norm_num))]
  by_cases c : E ≤ 100
  · apply crop 60 (1/20) (9/40) (by norm_num) hE (by linarith only [haE, c]) <;> norm_num
  by_cases d : E ≤ 200
  · apply crop 100 (1/10) (9/50) (by norm_num) (by linarith only [c]) (by linarith only [haE, d]) <;> norm_num
  by_cases f : E ≤ 400
  · apply crop 200 (1/5) (1/8) (by norm_num) (by linarith only [d]) (by linarith only [haE, f]) <;> norm_num
  · apply crop 400 (3/10) (7/80) (by norm_num) (by linarith only [f]) hsmall <;> norm_num

/-- Lemma 7.10. Norm ratios at least two force the ordinary global FP dimension
below 1000. No assumption on the complementary ordinary codegrees is needed.
Here h is the norm of E/D and L is the signed complementary product. -/
theorem quadratic_dimension_lt_1000_of_norm_ratio
    (D E N L p q t u v : ℝ) (h : ℕ)
    (hD : 0 < D) (hE : 0 < E) (hN : 0 < N) (hL : 100 ≤ L)
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1)
    (hh : 2 ≤ h) (integralTrace : ∃ z : ℤ, t + h/t = z)
    (ratio : t*D = E) (norm : N*(p-1/D) = D) (order : h*N ≤ E^2)
    (signedMass : q = t/h*p+(1-t^2/h)/E)
    (ordinaryMoment : p^2+(1-p)^2/2-2/N ≤ u)
    (signedMoment : v = pairMoment q-2/(h*N)-2/L)
    (twistMoment : u+v-1 ≤ (1+Real.sqrt (3*(E-1)))/E) : D < 1000 := by
  by_contra! large
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hn : (0 : ℝ) < h := by linarith only [hh']
  have NN : D < N*p := by
    rw [mul_sub] at norm
    exact lt_of_eq_of_lt norm.symm (sub_lt_self _ (mul_pos hN (by positivity)))
  have ND : D < N := NN.trans (by simpa using mul_lt_mul_of_pos_left hp' hN)
  have order' : 2*N ≤ E^2 := (mul_le_mul_of_nonneg_right hh' hN.le).trans order
  have E44 : 44 < E := by
    by_contra! low
    nlinarith only [mul_nonneg (sub_nonneg.mpr low) (show 0 ≤ 44+E by positivity), order', ND, large]
  let a := t/(h : ℝ)
  have apos : 0 < a := div_pos ht hn
  have scale : a*(h : ℝ) = t := div_mul_cancel₀ _ hn.ne'
  have aE : a ≤ E/2000 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2000)).mpr
    calc
      a*2000 ≤ a*((h:ℝ)*D) := mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left large hn.le, hh']) apos.le
      _ = E := by rw [← mul_assoc, scale, ratio]
  have small : a ≤ 3/10 := by
    obtain ⟨z, hz⟩ := integralTrace
    have gt : (h:ℝ)+1 < z := by
      rw [← hz]
      have : (h:ℝ)+1-t < h/t := (lt_div_iff₀ ht).mpr (by
        nlinarith only [mul_pos (show 0 < (h:ℝ)-t by linarith only [hh', ht']) (sub_pos.mpr ht')])
      linarith only [this]
    have gap : (h:ℝ)+2 ≤ z := by
      have zlt : (h : ℤ)+1 < z := by exact_mod_cast gt
      exact_mod_cast (show (h:ℤ)+2 ≤ z by omega)
    have mulgap : ((h:ℝ)+2)*t ≤ t^2+(h:ℝ) := by
      have := mul_le_mul_of_nonneg_right gap ht.le
      simp only [← hz, add_mul, div_mul_cancel₀ _ ht.ne'] at this
      linarith only [this]
    by_cases three : 3 ≤ h
    · have H : (3:ℝ) ≤ h := by exact_mod_cast three
      have th : t ≤ 3/10*(h:ℝ) := by
        nlinarith only [mulgap, mul_nonneg (sub_nonneg.mpr H) ht.le,
          mul_nonneg (sub_nonneg.mpr ht'.le) ht.le, hn]
      exact (div_le_iff₀ hn).mpr th
    · have eq : h = 2 := by omega
      subst h
      dsimp [a]
      norm_num at mulgap ⊢
      by_contra! bad
      nlinarith only [mulgap, mul_nonneg (show 0 ≤ t-3/5 by linarith only [bad])
        (show 0 ≤ 17/5-t by linarith only [ht'])]
  have qpos : 0 ≤ q-a*p := by
    rw [signedMass]
    change 0 ≤ a*p+(1-t^2/(h:ℝ))/E-a*p
    have sq : t^2 ≤ 1 := by nlinarith only [ht, ht', mul_nonneg (sub_nonneg.mpr ht'.le) ht.le]
    have : t^2/(h:ℝ) ≤ 1 := (div_le_one hn).mpr (by linarith only [sq, hh'])
    linarith only [div_nonneg (sub_nonneg.mpr this) hE.le]
  have qle : q ≤ a*p+1/E := by
    rw [signedMass]
    exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg (sq_nonneg _) hn.le)) hE.le) _
  have error : 2/N + 2/((h:ℝ)*N) + 2/L ≤ 23/1000 := by
    have n1000 := large.trans ND.le
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1000) n1000
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 2000)
      (show 2000 ≤ (h:ℝ)*N by nlinarith only [mul_le_mul_of_nonneg_left n1000 hn.le, hh'])
    have h3 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 100) hL
    linarith only [h1,h2,h3]
  rw [add_div] at twistMoment
  by_cases low : E < 60
  · have plow : 5/9 ≤ p := by
      have EP := mul_le_mul_of_nonneg_right order' hp.le
      have e60 : E^2 ≤ 3600 := by nlinarith only [mul_nonneg (show 0 ≤ 60-E by linarith) (show 0 ≤ 60+E by positivity)]
      nlinarith only [EP, mul_le_mul_of_nonneg_right e60 hp.le, NN, large]
    have qhigh : q ≤ 7/150 := by
      have eq := (div_le_iff₀ hE).mpr (show E/2000*E+1 ≤ 7/150*E by
        nlinarith only [mul_nonneg (show 0 ≤ 60-E by linarith) (show 0 ≤ E-100/3 by linarith)])
      have q' : q ≤ E/2000+1/E := qle.trans (add_le_add_left
        ((mul_le_of_le_one_right apos.le hp'.le).trans aE) _)
      calc
        _ ≤ E/2000+1/E := q'
        _ = (E/2000*E+1)/E := by field_simp
        _ ≤ _ := eq
    have Fq : pairMoment (7/150) ≤ pairMoment q := by
      unfold pairMoment
      nlinarith only [mul_nonneg (sub_nonneg.mpr qhigh) (show 0 ≤ 1-q-7/150 by linarith only [qhigh])]
    have Gp : 11/27 ≤ p^2+(1-p)^2/2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr plow) (show 0 ≤ p+5/9-2/3 by linarith only [plow])]
    have sr := sqrt_ratio_le (by linarith only [E44] : 1 ≤ E) E44.le (by norm_num : (0:ℝ) ≤ 263/1000) (by norm_num)
    have Ez := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ)<44) E44.le
    norm_num [pairMoment] at Fq
    unfold pairMoment at signedMoment
    linarith only [Fq, Gp, ordinaryMoment, signedMoment, error, twistMoment, sr, Ez]
  · have qF : pairMoment (a*p)-2/E ≤ pairMoment q := by
      unfold pairMoment
      have sm : (a*p)^2 ≤ q^2 := sq_le_sq' (by nlinarith only [qpos, mul_pos apos hp]) (by linarith only [qpos])
      simp only [div_eq_mul_inv] at qle ⊢
      nlinarith only [sm, qle]
    have tail := normRatio_intervals a E apos.le small (by linarith only [low]) aE
    have sq := square_lower a p
    simp only [div_eq_mul_inv] at tail sq qF ordinaryMoment signedMoment error twistMoment
    linarith only [tail, sq, qF, ordinaryMoment, signedMoment, error, twistMoment]

/-- Lemma 7.11. For unit norm the two moment formulas give a comparison
at tp. The lower bound for E keeps track of the complementary trace ratio. -/
theorem quadratic_unit_norm_comparison (D E N L p q t u v D₀ κ : ℝ)
    (hD : 0 < D) (hE : 0 < E) (hN : 0 < N) (hL : 100 ≤ L)
    (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/2)
    (ratio : t*D = E) (norm : N*(p-1/D) = D)
    (signedMass : q = t*p+(1-t^2)/E)
    (signedMoment : v = pairMoment q-2/N-2/L)
    (twistMoment : u+v-1 ≤ (1+Real.sqrt (3*(E-1)))/E)
    (hD₀ : D₀ ≤ D) (hκ : 0 ≤ κ) (order : κ*N ≤ E^2) :
    u + 2/N + pairMoment (t*p)-1-1/50 ≤ (3+Real.sqrt (3*(E-1)))/E ∧
    max (D₀*t) (Real.sqrt (D₀*κ/p)) ≤ E := by
  have mass : N*p > D := by
    rw [mul_sub] at norm
    linarith only [norm, mul_pos hN (show 0 < 1/D by positivity)]
  have scale : E/N < t*p := by
    apply (div_lt_iff₀ hN).mpr
    nlinarith only [mul_lt_mul_of_pos_left mass ht, ratio]
  have tp : 2*(t*p) ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hp' ht.le, ht']
  have convex : pairMoment (t*p) + (4*t*p-2)*((1-t^2)/E) ≤ pairMoment q := by
    unfold pairMoment
    nlinarith only [sq_nonneg (q-t*p), congrArg ((4*t*p-2)*·) (show (1-t^2)/E = q-t*p by linarith only [signedMass])]
  have budget : 4/N - (4*t*p-2)*((1-t^2)/E) ≤ 2/E := by
    apply (le_div_iff₀ hE).mpr
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hE.ne']
    have err : 4*t*p - (4*t*p-2)*(1-t^2) ≤ 2 := by
      nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr tp)]
    calc
      _ = 4*(E/N) - (4*t*p-2)*(1-t^2) := by ring
      _ ≤ _ := by linarith only [scale, err]
  have small := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 100) hL
  constructor
  · rw [add_div] at twistMoment ⊢
    simp only [div_eq_mul_inv] at signedMoment twistMoment small budget convex ⊢
    linarith only [signedMoment, twistMoment, small, convex, budget]
  · apply max_le
    · rw [← ratio, mul_comm D₀]
      exact mul_le_mul_of_nonneg_left hD₀ ht.le
    · apply Real.sqrt_le_iff.mpr ⟨hE.le, (div_le_iff₀ hp).mpr ?_⟩
      calc
        D₀*κ ≤ (N*p)*κ := mul_le_mul_of_nonneg_right (hD₀.trans mass.le) hκ
        _ = (κ*N)*p := by ring
        _ ≤ E^2*p := mul_le_mul_of_nonneg_right order hp.le

end CatLib.RankFour
