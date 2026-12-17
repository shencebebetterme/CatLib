/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:06:51 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrectionSum
public import CatLib.NumberTheory.MaclaurinBounds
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

/-- Maclaurin's bounds for the three non-trace coefficients of a quartic with
nonnegative roots. Clearing the denominators gives the integer search cutoffs. -/
theorem Coefficients.trace_bounds (P : Coefficients) {a b c d : ℝ}
    (roots : P.roots a b c d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    8*P.s ≤ 3*P.t^2 ∧ 16*P.k ≤ P.t^3 ∧ 256*P.h ≤ P.t^4 := by
  let xs : Multiset ℝ := a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0
  have pos : ∀ x ∈ xs, 0 ≤ x := by simpa [xs] using And.intro ha ⟨hb, hc, hd⟩
  have B := esymm_le_choose_mul_mean_pow xs pos 2
  have C := esymm_le_choose_mul_mean_pow xs pos 3
  have H := esymm_le_choose_mul_mean_pow xs pos 4
  norm_num [xs, Multiset.esymm, Multiset.powersetCard_one, Multiset.powersetCard_zero_right,
    Nat.choose] at B C H
  obtain ⟨t,s,k,h⟩ := roots
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show 8*(P.s:ℝ) ≤ 3*(P.t:ℝ)^2 by rw [s,t]; linarith only [B])
  · exact_mod_cast (show 16*(P.k:ℝ) ≤ (P.t:ℝ)^3 by rw [k,t]; linarith only [C])
  · exact_mod_cast (show 256*(P.h:ℝ) ≤ (P.t:ℝ)^4 by rw [h,t]; linarith only [H])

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
  obtain ⟨bound_s, bound_k, _⟩ := P.trace_bounds roots pa.le pb.le pc.le pd.le
  obtain ⟨t,s,k,h⟩ := roots
  have a2 : 0 < (a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ab)
  have b2 : 0 < (c-d)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr cd)
  have A : ((P.t^2-4*P.s+4*z : ℤ):ℝ)=(a+b-c-d)^2 := by push_cast; rw [t,s,paired]; ring
  have B : ((z^2-4*P.h : ℤ):ℝ)=(a*b-c*d)^2 := by push_cast; rw [h,paired]; ring
  have J : ((P.s^2+2*P.s*z-3*z^2-4*P.t*P.k+16*P.h : ℤ):ℝ)=((a-b)*(c-d))^2 := by
    push_cast; rw [s,k,t,h,paired]; ring

  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,A,B,J⟩
  · exact_mod_cast (show 0 ≤ (z:ℝ) by rw [paired]; positivity)
  · exact_mod_cast (show 4*(z:ℝ) ≤ (P.t:ℝ)^2 by rw [t,paired]; nlinarith only [a2,b2,mul_pos (add_pos pa pb) (add_pos pc pd)])
  · exact_mod_cast (show (z:ℝ) < P.s by rw [s,paired]; nlinarith only [mul_pos (add_pos pa pb) (add_pos pc pd)])
  · exact bound_s
  · have hn := (sq_nonneg (a+b-c-d)).trans_eq A.symm
    have m : 0 ≤ P.t^2-4*P.s+4*z := by exact_mod_cast hn
    omega
  · exact_mod_cast (sq_nonneg (a*b-c*d)).trans_eq B.symm
  · exact_mod_cast (show 0 < (P.k:ℝ) by rw [k]; positivity)
  · exact bound_k
  · exact_mod_cast (show ((P.t:ℝ)*z-2*P.k)^2=((P.t:ℝ)^2-4*P.s+4*z)*((z:ℝ)^2-4*P.h) by rw [t,s,k,h,paired]; ring)
  · exact_mod_cast (show 0 < (P.t:ℝ)^2-2*P.s-2*z by rw [t,s,paired]; nlinarith only [a2,b2])
  · exact_mod_cast (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr cd))).trans_eq J.symm

end CatLib.RankFour.QuarticBounds.Outside
