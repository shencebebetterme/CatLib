/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Quadratic.QuadraticDescentArithmetic
public import Mathlib.Basic.Complex.Basic

/-! # Positive conjugate pairs and rank-three reciprocal codegrees -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree

/-- The real values and integral elementary symmetric functions of a pair
of conjugate codegrees, together with the third rational codegree. -/
structure CodegreePair where
  x : ℝ
  y : ℝ
  a : ℤ
  b : ℤ
  g : ℤ
  positive_x : 0 < x
  positive_y : 0 < y
  unit_bound : 2 ≤ g
  trace_eq : (a : ℝ) = x+y
  norm_eq : (b : ℝ) = x*y
  reciprocal : a*g = b*(g-1)

namespace CodegreePair
variable (P : CodegreePair)

/-- Taking real parts of spherical dimensions yields a positive pair. -/
def ofComplex {x y : ℂ} (a b g : ℤ) (hg : 2 ≤ g)
    (hx : 0 < x.re ∧ x.im = 0) (hy : 0 < y.re ∧ y.im = 0)
    (tr : (a : ℂ) = x+y) (bt : (b:ℂ) = x*y) (sum : x⁻¹+y⁻¹+(g:ℂ)⁻¹ = 1) :
    CodegreePair := by
  have nx : x ≠ 0 := fun e => by simp [e] at hx
  have ny : y ≠ 0 := fun e => by simp [e] at hy
  have ng : (g:ℂ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  refine ⟨x.re,y.re,a,b,g,hx.1,hy.1,hg,?_,?_,?_⟩
  · simpa using congrArg Complex.re tr
  · simpa [Complex.mul_re,hx.2] using congrArg Complex.re bt
  · have eq : (a:ℂ)*g=b*(g-1) := by
      rw [tr,bt]
      field_simp [nx,ny,ng] at sum
      linear_combination sum
    exact_mod_cast eq

theorem norm_positive : 0 < P.b := by
  exact_mod_cast (P.norm_eq ▸ mul_pos P.positive_x P.positive_y : 0 < (P.b:ℝ))

theorem trace_discriminant (ne : P.x ≠ P.y) : 4*P.b < P.a^2 := by
  have : 4*(P.b:ℝ) < (P.a:ℝ)^2 := by rw [P.trace_eq,P.norm_eq]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  exact_mod_cast this

/-- The integral factor common to the quadratic coefficients in (21). -/
theorem factor : ∃ v : ℤ, 0 < v ∧ P.a=v*(P.g-1) ∧ P.b=v*P.g := by
  let v := P.b-P.a
  have be : P.b=v*P.g := by dsimp [v]; linear_combination P.reciprocal
  have pos : 0<v := pos_of_mul_pos_left (be ▸ P.norm_positive) (by linarith only [P.unit_bound] : 0 ≤ P.g)
  refine ⟨v,pos,?_,be⟩
  dsimp [v]
  linear_combination P.reciprocal

/-- Comparing the norm branches, the larger trace can occur only if the
two conjugate pairs have equal norms and satisfy the unit trace gap. -/
theorem impossible (Q : CodegreePair) (ne : P.x ≠ P.y) (nq : Q.x ≠ Q.y)
    (dec : Q.a+Q.g < P.a+P.g) (par : (P.a+P.g)%4=(Q.a+Q.g)%4)
    (x y : ℤ) (sq : P.g=1+x^2+y^2) (div : P.b ∣ Q.b) (divg : P.g^2 ∣ Q.b)
    (traceRatio : P.b=Q.b → ∃ z z' s : ℤ,
      (z:ℝ)=P.x/Q.x+P.y/Q.y ∧ (z':ℝ)=P.x/Q.y+P.y/Q.x ∧ (s:ℝ)=Q.x/Q.y+Q.y/Q.x) : False := by
  obtain ⟨v,vp,va,vb⟩ := P.factor
  obtain ⟨w,wh⟩ := div
  have wp : 0<w := pos_of_mul_pos_right (wh ▸ Q.norm_positive) P.norm_positive.le
  have wn := quadratic_norm_eq_of_impure P.unit_bound Q.unit_bound vp wp va vb
      (wh.trans (mul_comm _ _)) Q.reciprocal divg dec (P.trace_discriminant ne) par sq
  have eq : P.b=Q.b := by simpa [wn] using wh.symm
  obtain ⟨T,T',S,t,t',s⟩ := traceRatio eq
  have norm : P.x*P.y = Q.x*Q.y := P.norm_eq.symm.trans ((congrArg (fun i : ℤ => (i:ℝ)) eq).trans Q.norm_eq)
  have regla (A : CodegreePair) : (A.x+A.y)*(A.g:ℝ)=(A.x*A.y)*(A.g-1) := by
    rw [←A.trace_eq,←A.norm_eq]
    exact_mod_cast A.reciprocal
  have decr : Q.x+Q.y+(Q.g:ℝ)<P.x+P.y+(P.g:ℝ) := by rw [←Q.trace_eq,←P.trace_eq]; exact_mod_cast dec
  have hg : (2:ℝ) ≤ P.g := by exact_mod_cast P.unit_bound
  have hh : (2:ℝ) ≤ Q.g := by exact_mod_cast Q.unit_bound
  rcases lt_or_gt_of_ne ne with p | p <;> rcases lt_or_gt_of_ne nq with q | q
  · exact equal_norm_impurity_impossible P.positive_x Q.positive_x p q hg hh
      (by simpa [mul_comm] using norm) (by simpa [mul_comm,add_comm] using regla P)
      (by simpa [mul_comm,add_comm] using regla Q) (by simpa [add_comm Q.x Q.y,add_comm P.x P.y] using decr)
      T S (by simpa [add_comm] using t) (by simpa [add_comm] using s)
  · exact equal_norm_impurity_impossible P.positive_x Q.positive_y p q hg hh
      (by simpa [mul_comm] using norm) (by simpa [mul_comm,add_comm] using regla P) (regla Q)
      (by simpa [add_comm P.x P.y] using decr) T' S (by simpa [add_comm] using t') (by simpa [add_comm] using s)
  · exact equal_norm_impurity_impossible P.positive_y Q.positive_x p q hg hh
      (by simpa [mul_comm] using norm) (regla P) (by simpa [mul_comm,add_comm] using regla Q)
      (by simpa [add_comm Q.x Q.y] using decr) T' S t' (by simpa [add_comm] using s)
  · exact equal_norm_impurity_impossible P.positive_y Q.positive_y p q hg hh norm (regla P) (regla Q) decr
      T S t (by simpa [add_comm] using s)

/-- When the two signed codegrees coincide, the reciprocal sum forces the
repeated value to be three or four. A signed Casimir trace above nine eliminates
three. Divisibility excludes four for rational character codegree above two. -/
theorem repeated_impossible (Q : CodegreePair) (repeated : Q.x = Q.y)
    (traceLower : 9 < Q.a+Q.g) (g : ℤ) (hg : 2 < g) (x y : ℤ)
    (square : g=1+x^2+y^2) (div : g^2 ∣ Q.b) : False := by
  have sq : Q.a^2=4*Q.b := by
    have eq : (Q.a:ℝ)^2=4*(Q.b:ℝ) := by rw [Q.trace_eq,Q.norm_eq,repeated]; ring
    exact_mod_cast eq
  have even : 2 ∣ Q.a := by
    have : 2 ∣ Q.a^2 := ⟨2*Q.b,by linarith only [sq]⟩
    rw [pow_two] at this
    exact (Int.prime_two.dvd_mul.mp this).elim id id
  obtain ⟨v,va⟩ := even
  have vb : Q.b=v^2 := by rw [va] at sq; nlinarith only [sq]
  have vp : 0<v := by
    have t : 0 < (Q.a:ℝ) := Q.trace_eq ▸ add_pos Q.positive_x Q.positive_y
    have : 0<Q.a := by exact_mod_cast t
    omega
  have r := Q.reciprocal
  rw [va,vb] at r
  have factor : v*(Q.g-1)=2*Q.g := by
    apply mul_left_cancel₀ (show v≠0 by omega)
    linear_combination -r
  have d : (v-2)*(Q.g-1)=2 := by linear_combination factor
  have gpos := Q.unit_bound
  have lo : 0<v-2 := pos_of_mul_pos_left (by rw [d];decide) (show 0≤Q.g-1 by omega)
  have hi : v-2 ≤ 2 := Int.le_of_dvd (by decide) ⟨Q.g-1,d.symm⟩
  have y4 : v=4 := by
    by_contra! bad
    have v3 : v=3 := by omega
    rw [v3] at d va
    nlinarith only [d,traceLower,va]
  rw [vb,y4] at div
  have bd := Int.le_of_dvd (by decide : 0<(4:ℤ)^2) div
  have gu : g ≤ 4 := by
    by_contra! h
    nlinarith only [bd,mul_self_le_mul_self (show (0:ℤ) ≤ 5 by decide) (show 5 ≤ g by omega)]
  interval_cases g
  · norm_num at div
  · exact integer_character_codegree_mod_eight x y (by omega)

end CodegreePair
end CatLib.RankThree
