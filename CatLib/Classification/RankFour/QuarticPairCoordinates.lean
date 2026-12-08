module

public import CatLib.Classification.RankFour.QuarticCorrectionSum
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Tactic.ComputeDegree

/-! # Invariant quartic pairs and their integral parameters

Writing the four real roots in their two pairs gives the two squared
differences and the product of the pair discriminants used in rank-four
Lemma 9.4. Positivity supplies the coefficient bounds of the enumeration.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open Polynomial

noncomputable def Coefficients.polynomial (P : Coefficients) : ℤ[X] :=
  X^4-C P.t*X^3+C P.s*X^2-C P.k*X+C P.h

theorem Coefficients.no_integer_root (P : Coefficients) (irr : Irreducible P.polynomial) (n : ℤ) :
    (((n-P.t)*n+P.s)*n-P.k)*n+P.h ≠ 0 := by
  have hdeg : P.polynomial.natDegree=4 := by
    unfold Coefficients.polynomial
    compute_degree!
  intro root
  apply irr.not_isRoot_of_natDegree_ne_one (by omega) (x := n)
  change P.polynomial.eval n = 0
  simp only [Coefficients.polynomial,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  nlinarith only [root]

/-- All geometric inequalities which control the bounded loops, together
with the square class of the product of the two quadratic discriminants. -/
theorem pair_coordinates (P : Coefficients) (z : ℤ) {a b c d : ℝ}
    (roots : P.roots a b c d) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d)
    (paired : (z:ℝ)=a*b+c*d) (ab : a≠b) (cd : c≠d) :
    0 ≤ z ∧ 4*z ≤ P.t^2 ∧ z<P.s ∧ 8*P.s ≤ 3*P.t^2 ∧
    4*P.s ≤ P.t^2+4*z ∧ 0 ≤ z^2-4*P.h ∧ 0<P.k ∧ 16*P.k ≤ P.t^3 ∧
    (P.t*z-2*P.k)^2=(P.t^2-4*P.s+4*z)*(z^2-4*P.h) ∧
    0<P.t^2-2*P.s-2*z ∧ 0<P.s^2+2*P.s*z-3*z^2-4*P.t*P.k+16*P.h ∧
    ((P.t^2-4*P.s+4*z : ℤ):ℝ)=(a+b-c-d)^2 ∧
    ((z^2-4*P.h : ℤ):ℝ)=(a*b-c*d)^2 ∧
    ((P.s^2+2*P.s*z-3*z^2-4*P.t*P.k+16*P.h : ℤ):ℝ)=((a-b)*(c-d))^2 := by
  obtain ⟨t,s,k,h⟩ := roots
  have a2 : 0 < (a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ab)
  have b2 : 0 < (c-d)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr cd)
  have A : ((P.t^2-4*P.s+4*z : ℤ):ℝ)=(a+b-c-d)^2 := by push_cast; rw [t,s,paired]; ring
  have B : ((z^2-4*P.h : ℤ):ℝ)=(a*b-c*d)^2 := by push_cast; rw [h,paired]; ring
  have J : ((P.s^2+2*P.s*z-3*z^2-4*P.t*P.k+16*P.h : ℤ):ℝ)=((a-b)*(c-d))^2 := by
    push_cast; rw [s,k,t,h,paired]; ring
  have scale (x y u v : ℝ) (hx : 0≤x) (hy : 0≤y) (hu : 0≤u) (hv : 0≤v) :
      16*(x*y*u+x*y*v+x*u*v+y*u*v) ≤ (x+y+u+v)^3 := by
    have first := mul_nonneg (sq_nonneg (x-y)) (add_nonneg hu hv)
    have second := mul_nonneg (sq_nonneg (u-v)) (add_nonneg hx hy)
    have last := mul_nonneg (sq_nonneg (x+y-(u+v))) (add_nonneg (add_nonneg hx hy) (add_nonneg hu hv))
    nlinarith only [first,second,last]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,A,B,J⟩
  · exact_mod_cast (show 0 ≤ (z:ℝ) by rw [paired]; positivity)
  · exact_mod_cast (show 4*(z:ℝ) ≤ (P.t:ℝ)^2 by rw [t,paired]; nlinarith only [a2,b2,mul_pos (add_pos pa pb) (add_pos pc pd)])
  · exact_mod_cast (show (z:ℝ) < P.s by rw [s,paired]; nlinarith only [mul_pos (add_pos pa pb) (add_pos pc pd)])
  · exact_mod_cast (show 8*(P.s:ℝ) ≤ 3*(P.t:ℝ)^2 by rw [s,t]; nlinarith only [a2,b2,sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),sq_nonneg (b-d)])
  · have hn := (sq_nonneg (a+b-c-d)).trans_eq A.symm
    have m : 0 ≤ P.t^2-4*P.s+4*z := by exact_mod_cast hn
    omega
  · exact_mod_cast (sq_nonneg (a*b-c*d)).trans_eq B.symm
  · exact_mod_cast (show 0 < (P.k:ℝ) by rw [k]; positivity)
  · exact_mod_cast (show 16*(P.k:ℝ) ≤ (P.t:ℝ)^3 by rw [k,t]; exact scale _ _ _ _ pa.le pb.le pc.le pd.le)
  · exact_mod_cast (show ((P.t:ℝ)*z-2*P.k)^2=((P.t:ℝ)^2-4*P.s+4*z)*((z:ℝ)^2-4*P.h) by rw [t,s,k,h,paired]; ring)
  · exact_mod_cast (show 0 < (P.t:ℝ)^2-2*P.s-2*z by rw [t,s,paired]; nlinarith only [a2,b2])
  · exact_mod_cast (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr cd))).trans_eq J.symm

end CatLib.RankFour.QuarticBounds.Outside
