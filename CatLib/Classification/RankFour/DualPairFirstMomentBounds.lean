/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:43:36 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairRealComplement
public import Mathlib.Tactic

/-! # The two-family numerical reduction for a dual pair -/

@[expose] public section
namespace CatLib.RankFour

/-- The norm of the integral quotient D/f is at least one. Together
with the reciprocal identity and a single forced twist atom this rules
out f ≥ 8. -/
theorem dualPair_repeated_lt_eight {D d f : ℝ} (dp : 0<d) (fp : 0<f) (top : f≤D)
    (recip : 1/D+1/d+2/f=1) (norm : f^2≤D*d) (atom : 2*(1/d)^2≤1+1/D) : f<8 := by
  by_contra! large
  have Dp := fp.trans_le top
  have a : 1/D≤1/8 := one_div_le_one_div_of_le (by norm_num) (large.trans top)
  have b : 2/f≤1/4 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) large
    rw [show 2/f=2*(1/f) by ring]
    linarith
  have d₀ : 5/8≤1/d := by linarith only [a,b,recip]
  have d₁ : d≤8/5 := by
    have := (le_div_iff₀ dp).mp d₀
    linarith
  have D₀ : 40≤D := by
    have := mul_le_mul_of_nonneg_left d₁ Dp.le
    nlinarith only [this,norm,sq_le_sq₀ (by norm_num : (0:ℝ)≤8) fp.le |>.mpr large]
  have a' : 1/D≤1/40 := one_div_le_one_div_of_le (by norm_num) D₀
  have d₂ : 29/40≤1/d := by linarith only [recip,a',b]
  nlinarith only [a',atom,sq_le_sq₀ (by norm_num : (0:ℝ)≤29/40) (one_div_pos.mpr dp).le |>.mpr d₂]

/-- The opposite parity of the two nonreal character parameters leaves
precisely the codegrees three and four below eight. -/
theorem repeated_three_or_four (P : PairForm) (small : P.g<8) : P.g=3 ∨ P.g=4 := by
  let A := P.e-P.f
  let t := P.c-P.d
  have h : 2+A^2+2*t^2<8 := small
  have bounds {x : ℤ} (b : x^2<6) : -2≤x ∧ x≤2 := by
    constructor <;> by_contra! bad
    · nlinarith only [b,mul_self_le_mul_self (by norm_num : (0:ℤ)≤3) (show 3≤-x by omega)]
    · nlinarith only [b,mul_self_le_mul_self (by norm_num : (0:ℤ)≤3) (show 3≤x by omega)]
  have ⟨al,ah⟩ := bounds (show A^2<6 by nlinarith only [h,sq_nonneg t])
  have ⟨tl,th⟩ := bounds (show t^2<6 by nlinarith only [h,sq_nonneg A,sq_nonneg t])
  have parity : A%2≠t%2 := pairCodegree_parity P.associative
  change 2+A^2+2*t^2=3 ∨ 2+A^2+2*t^2=4
  clear_value A t
  interval_cases A <;> interval_cases t <;> norm_num at *

/-- The real codegree product divided by f² is rational by the reciprocal
identity; its algebraic integrality gives the lower bound used above. -/
theorem dualPair_norm_ge {D d : ℝ} {g m : ℤ} (dp : 0<D) (dp' : 0<d) (fg : 2<g)
    (sum : D+d=(m:ℝ)) (recip : 1/D+1/d+2/(g:ℝ)=1)
    (integral : IsIntegral ℤ (((D/(g:ℝ))*(d/(g:ℝ)):ℝ):ℂ)) : (g:ℝ)^2≤D*d := by
  let q : ℚ := (m:ℚ)/(g*(g-2))
  have gp : 2<(g:ℝ) := by exact_mod_cast fg
  have pos : 0<(g:ℝ) := by linarith
  have hn : (g:ℝ)-2≠0 := by linarith
  have eq : (q:ℝ)=(D/g)*(d/g) := by
    dsimp [q]
    push_cast
    field_simp [dp.ne',dp'.ne',pos.ne'] at recip
    field_simp [pos.ne',hn]
    rw [←sum]
    linear_combination recip
  have qi : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B:=ℂ)).mp (by
    change IsIntegral ℤ (q:ℂ)
    rwa [←Complex.ofReal_ratCast,eq])
  obtain ⟨n,hn'⟩ := IsIntegrallyClosed.isIntegral_iff.mp qi
  change (n:ℚ)=q at hn'
  have nval : (n:ℝ)=(D/g)*(d/g) := (by exact_mod_cast hn' : (n:ℝ)=(q:ℝ)) |>.trans eq
  have posn : (0:ℝ)<n := nval ▸ mul_pos (div_pos dp pos) (div_pos dp' pos)
  have nz : (0:ℤ)<n := by exact_mod_cast posn
  have one : (1:ℝ)≤n := by exact_mod_cast (show (1:ℤ)≤n by omega)
  rw [nval,div_mul_div_comm] at one
  rw [pow_two]
  exact (one_le_div (mul_pos pos pos)).mp one

end CatLib.RankFour
