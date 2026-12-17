/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:54:57 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticQuadraticCorrection
public import Mathlib.Data.Rat.Cast.Order

/-! # The quartic conjugate correction in polynomial coefficients

Evaluation of the logarithmic derivative at the imaginary unit recovers
the full correction sum. A Taylor expansion then certifies a dyadic
lower bound for the one root removed from that sum.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside

structure Coefficients where
  t : ℤ
  s : ℤ
  k : ℤ
  h : ℤ
  deriving DecidableEq

/-- The four real roots give the elementary-symmetric coefficients. -/
def Coefficients.roots (P : Coefficients) (a b c d : ℝ) : Prop :=
  (P.t:ℝ)=a+b+c+d ∧ (P.s:ℝ)=a*b+a*c+a*d+b*c+b*d+c*d ∧
  (P.k:ℝ)=a*b*c+a*b*d+a*c*d+b*c*d ∧ (P.h:ℝ)=a*b*c*d

def weight {K : Type*} [Field K] (x : K) : K := (x/3+1/2)^2/(x^2+1)

/-- Rational expression for the sum of the four weights. The factors A+iB
and C+iD are respectively the polynomial and its derivative at i. -/
def Coefficients.total (P : Coefficients) : ℚ :=
  let A : ℚ := 1-P.s+P.h
  let B : ℚ := P.t-P.k
  let C : ℚ := 3*P.t-P.k
  let D : ℚ := 2*P.s-4
  4/9-(C*A+D*B)/(3*(A^2+B^2))-5*(D*A-C*B)/(36*(A^2+B^2))

theorem total_eq (P : Coefficients) {a b c d : ℝ} (roots : P.roots a b c d) :
    (P.total:ℝ) = weight a+weight b+weight c+weight d := by
  obtain ⟨t,s,k,h⟩ := roots
  let A : ℝ := 1-P.s+P.h
  let B : ℝ := P.t-P.k
  let C : ℝ := 3*P.t-P.k
  let D : ℝ := 2*P.s-4
  have den : A^2+B^2=(a^2+1)*(b^2+1)*(c^2+1)*(d^2+1) := by
    dsimp [A,B]; rw [s,h,t,k]; ring
  have linear : -(C*A+D*B) = a*(b^2+1)*(c^2+1)*(d^2+1) + b*(a^2+1)*(c^2+1)*(d^2+1)
      + c*(a^2+1)*(b^2+1)*(d^2+1) + d*(a^2+1)*(b^2+1)*(c^2+1) := by
    dsimp [A,B,C,D]; rw [t,k,s,h]; ring
  have scalar : -(D*A-C*B) = (b^2+1)*(c^2+1)*(d^2+1) + (a^2+1)*(c^2+1)*(d^2+1)
      + (a^2+1)*(b^2+1)*(d^2+1) + (a^2+1)*(b^2+1)*(c^2+1) := by
    dsimp [A,B,C,D]; rw [t,k,s,h]; ring
  have cast : (P.total:ℝ) = 4/9-(C*A+D*B)/(3*(A^2+B^2))-5*(D*A-C*B)/(36*(A^2+B^2)) := by
    dsimp [Coefficients.total,A,B,C,D]; push_cast; rfl
  have lin := congrArg Neg.neg linear
  have sc := congrArg Neg.neg scalar
  rw [neg_neg] at lin sc
  rw [cast,lin,sc,den]
  unfold weight
  field_simp [show 0 < a^2+1 by positivity,show 0 < b^2+1 by positivity,
    show 0 < c^2+1 by positivity,show 0 < d^2+1 by positivity]
  ring

/-- The alternating Taylor coefficients certify positivity at every
point at or to the left of the proposed rational lower bound. -/
def Coefficients.leftOfRoots (P : Coefficients) (z : ℚ) : Prop :=
  0 < z^4-P.t*z^3+P.s*z^2-P.k*z+P.h ∧
  4*z^3-3*P.t*z^2+2*P.s*z-P.k ≤ 0 ∧
  0 ≤ 6*z^2-3*P.t*z+P.s ∧ 4*z ≤ P.t

instance (P : Coefficients) (z : ℚ) : Decidable (P.leftOfRoots z) := by unfold Coefficients.leftOfRoots; infer_instance

theorem leftOfRoots_le (P : Coefficients) (z : ℚ) (good : P.leftOfRoots z)
    {a b c d : ℝ} (roots : P.roots a b c d) : (z:ℝ) ≤ a := by
  obtain ⟨t,s,k,h⟩ := roots
  obtain ⟨p,p₁,p₂,p₃⟩ := good
  let x : ℝ := z
  have p0 : 0 < x^4-P.t*x^3+P.s*x^2-P.k*x+P.h := by dsimp [x]; exact_mod_cast p
  have p1 : 0 ≤ -(4*x^3-3*P.t*x^2+2*P.s*x-P.k) := neg_nonneg.mpr (by dsimp [x]; exact_mod_cast p₁)
  have p2 : 0 ≤ 6*x^2-3*P.t*x+P.s := by dsimp [x]; exact_mod_cast p₂
  have p3 : 0 ≤ P.t-4*x := sub_nonneg.mpr (by dsimp [x]; exact_mod_cast p₃)
  have zero : a^4-P.t*a^3+P.s*a^2-P.k*a+P.h=0 := by rw [t,s,k,h]; ring
  by_contra! low
  have pos : 0 < x-a := sub_pos.mpr low
  nlinarith only [p0,zero,mul_nonneg p1 pos.le,mul_nonneg p2 (sq_nonneg (x-a)),
    mul_nonneg p3 (pow_nonneg pos.le 3),sq_nonneg ((x-a)^2)]

/-- Integer bisection of the interval [0,1], taking a left endpoint only
when the Taylor-coefficient test proves it is below every root. -/
def lower (P : Coefficients) : ℕ → ℚ → ℚ → ℚ
  | 0, a, _ => a
  | n+1, a, b => let z := (a+b)/2
                 if P.leftOfRoots z then lower P n z b else lower P n a z

theorem lower_le (P : Coefficients) (n : ℕ) (a b : ℚ) {x y z w : ℝ}
    (roots : P.roots x y z w) (h : (a:ℝ) ≤ x) : (lower P n a b : ℝ) ≤ x := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih =>
    simp only [lower]
    split_ifs with guard
    · exact ih _ _ (leftOfRoots_le P _ guard roots)
    · exact ih _ _ h

theorem le_lower (P : Coefficients) (n : ℕ) (a b : ℚ) (h : a ≤ b) : a ≤ lower P n a b := by
  induction n generalizing a b with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [lower]
    split_ifs
    · exact (show a ≤ (a+b)/2 by linarith only [h]).trans (ih _ _ (by linarith only [h]))
    · exact ih _ _ (by linarith only [h])

/-- On a subinterval of [0,1] the minimum of the weight is at an
endpoint. It increases up to 2/3, then decreases. -/
theorem min_weight_le {u x : ℝ} (up : 0 ≤ u) (ux : u ≤ x) (x1 : x ≤ 1) :
    min (weight u) (weight 1) ≤ weight x := by
  have pos (r : ℝ) : 0 < r^2+1 := by positivity
  by_cases cap : x ≤ 2/3
  · apply (min_le_left ..).trans
    apply (div_le_div_iff₀ (pos u) (pos x)).mpr
    have form : 0 ≤ (x-u)*(12+(-5)*(u+x)-12*u*x) := by
      apply mul_nonneg (sub_nonneg.mpr ux)
      have product : u*x ≤ (2/3:ℝ)*(2/3) := mul_le_mul (ux.trans cap) cap (up.trans ux) (by norm_num)
      linarith only [cap,ux,product]
    nlinarith only [form]
  · apply (min_le_right ..).trans
    apply (div_le_div_iff₀ (pos 1) (pos x)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr x1) (show 0 ≤ 17*x-7 by linarith only [lt_of_not_ge cap])]

end CatLib.RankFour.QuarticBounds.Outside
