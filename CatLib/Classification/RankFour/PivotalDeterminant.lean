/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:47:30 +08:00
-/
module

public import CatLib.Classification.RankFour.PivotalConcentration
public import CatLib.Classification.RankFour.RealCharacterFrame

/-! # Singularity of the largest fusion matrix under DPP concentration -/
@[expose] public section
noncomputable section

namespace CatLib.RankFour

private theorem cubic_amgm {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  have least (a b c : ℝ) (ha : 0≤a) (ab : a≤b) (ac : a≤c) :
      27*a*b*c ≤ (a+b+c)^3 := by
    have pos : 0≤(b-a)^2-(b-a)*(c-a)+(c-a)^2 := by
      nlinarith only [sq_nonneg (b-c),mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr ac)]
    have cube := pow_nonneg (add_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr ac)) 3
    nlinarith only [mul_nonneg ha pos,cube]
  rcases le_total x y with h | h
  · rcases le_total x z with g | g
    · exact least _ _ _ hx h g
    · nlinarith only [least _ _ _ hz g (g.trans h)]
  · rcases le_total y z with g | g
    · nlinarith only [least _ _ _ hy h g]
    · nlinarith only [least _ _ _ hz (g.trans h) g]

/-- Orthogonality and concentration force a zero integral determinant and
place all three remaining eigenvalues in the open interval (-1/2,1/2). -/
theorem pivotal_determinant_and_small_roots {t x u v w p q r : ℝ} {n : ℤ}
    (large : 60≤t) (dimension : x^2≤t^2)
    (hp : 1/4<p) (hq : 1/4<q) (hr : 1/4<r) (prod : 1/36<p*q*r)
    (concentration : t*(p*u^2+q*v^2+r*w^2)<7/2)
    (det : (n:ℝ)=x*u*v*w) :
    n=0 ∧ |u|<1/2 ∧ |v|<1/2 ∧ |w|<1/2 := by
  have tp : 0<t := by linarith
  let U := t*p*u^2
  let V := t*q*v^2
  let W := t*r*w^2
  have Up : 0≤U := mul_nonneg (mul_nonneg tp.le (by linarith)) (sq_nonneg _)
  have Vp : 0≤V := mul_nonneg (mul_nonneg tp.le (by linarith)) (sq_nonneg _)
  have Wp : 0≤W := mul_nonneg (mul_nonneg tp.le (by linarith)) (sq_nonneg _)
  have sum : U+V+W<7/2 := by dsimp [U,V,W]; linarith only [concentration]
  have amgm := cubic_amgm Up Vp Wp
  have bound : 27*U*V*W<(7/2:ℝ)^3 :=
    amgm.trans_lt (pow_lt_pow_left₀ sum (by positivity) (by decide))
  have zero : n=0 := by
    by_contra hn
    have nlarge : 1≤(n:ℝ)^2 := by
      exact_mod_cast (show (1:ℤ)≤n^2 by have := sq_pos_of_ne_zero hn; omega)
    have xbound := mul_le_mul_of_nonneg_right dimension (show 0≤27*U*V*W by positivity)
    have bound' := mul_lt_mul_of_pos_left bound (sq_pos_of_pos tp)
    have step : (n:ℝ)^2*(27*t*(p*q*r)) < (7/2:ℝ)^3 := by
      apply lt_of_mul_lt_mul_left (a:=t^2) (by
        dsimp [U,V,W] at xbound bound'
        rw [det]
        nlinarith only [xbound,bound']) (by positivity)
    have low : 27*t*(p*q*r) > (7/2:ℝ)^3 := by
      nlinarith only [mul_lt_mul_of_pos_left prod tp,large]
    nlinarith only [low,step,mul_nonneg (sub_nonneg.mpr nlarge) (by linarith only [low] : 0≤27*t*(p*q*r))]
  have small (a b : ℝ) (hb : 1/4<b) (h : t*b*a^2<7/2) : |a|<1/2 := by
    apply abs_lt_of_sq_lt_sq _ (by norm_num)
    have htb : 15≤t*b := by nlinarith only [mul_lt_mul_of_pos_left hb tp,large]
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr htb) (sq_nonneg a)]
  exact ⟨zero,small u p hp (by change U<_; linarith),small v q hq (by change V<_; linarith),
    small w r hr (by change W<_; linarith)⟩

/-- The two short-indicator bounds force the largest fusion matrix of a
hypothetical large table to be singular. Rows are ordered with the
positive character first and the largest simple in column one. -/
theorem pivotal_singular_column {P : Parameters} {d : Fin 4 → ℝ}
    (R : P.RealCharacterFrame d) {t : ℝ} (large : 60≤t)
    (total : R.degree 0=t^2) (positive : ∀ j, 0≤d j)
    (xy : d 2≤d 1) (xz : d 3≤d 1)
    (short₂ : 9*t^2*(∑ a,((R.degree a)⁻¹)^2)≤3*t^2+4+2*(∑ i,d i))
    (short₃ : 36*t^2*(∑ a,((R.degree a)⁻¹)^2)≤
      10*t^2+16+8*(∑ i,d i)+2*(∑ i,d i*(P.tensor i i i : ℝ))) :
    (∏ a,R.row a 1)=0 ∧ (∀ a ≠ 0, |R.row a 1| < 1/2) ∧
      (∀ a ≠ 0, 2 < R.degree a ∧ R.degree a < 4) ∧ t^2-d 1^2<7*t/2 := by
  let q (a : Fin 4) := (R.degree a)⁻¹
  have qdef (a) : (R.degree a)⁻¹=q a := rfl
  have un : d 0=1 := R.first ▸ (R.character 0).1
  have unitrow a : R.row a 0=1 := (R.character a).1
  have tp : 0<t := by linarith
  have recip : t^2*q 0=1 := by simp [q,total,tp.ne']
  have mass := R.column_pair 0 0
  simp only [unitrow,one_mul,one_div,ite_true,qdef,Fin.sum_univ_four] at mass
  have dim := total
  simp only [Parameters.RealCharacterFrame.degree,R.first,Fin.sum_univ_four,un,one_pow] at dim
  simp only [qdef,Fin.sum_univ_four,un] at short₂ short₃
  have sumD : d 1+d 2+d 3 ≤ 7*t/4 := by
    apply (sq_le_sq₀ (add_nonneg (add_nonneg (positive 1) (positive 2)) (positive 3)) (by positivity)).mp
    nlinarith only [dim,sq_nonneg (d 1-d 2),sq_nonneg (d 1-d 3),sq_nonneg (d 2-d 3),sq_nonneg t]
  obtain ⟨g₁,g₂,g₃,prod⟩ := pivotal_reciprocal_concentration large recip mass sumD (by linarith only [short₂])
  have small (a : Fin 4) (ha : a≠0) : R.degree a<4 := by
    have g : 1/4<q a := by fin_cases a <;> first | contradiction | exact g₁.1 | exact g₂.1 | exact g₃.1
    rw [←qdef,←one_div,lt_div_iff₀ (R.degree_pos _)] at g
    linarith
  let A := d 1*(P.tensor 1 1 1 : ℝ)+d 2*(P.tensor 2 2 2 : ℝ)+d 3*(P.tensor 3 3 3 : ℝ)
  have variance : (1-q 0)^2 ≤ 3*((q 1)^2+(q 2)^2+(q 3)^2) := by
    rw [show 1-q 0=q 1+q 2+q 3 by linarith only [mass]]
    nlinarith only [sq_nonneg (q 1-q 2),sq_nonneg (q 1-q 3),sq_nonneg (q 2-q 3)]
  have zero : (P.tensor 0 0 0 : ℝ)=1 := by exact_mod_cast (rfl : P.tensor 0 0 0 = 1)
  rw [zero] at short₃
  have lower : t^2-25-4*(d 1+d 2+d 3)≤A := by
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_left variance (sq_nonneg t),recip,
      sq_nonneg (t*q 0),short₃]
  have hi i := mul_le_mul_of_nonneg_left (R.diagonal_upper i small) (positive i)
  simp only [total,div_eq_mul_inv] at hi
  have dominance := pivotal_dimension_concentration large (positive 1) (positive 2) (positive 3)
    xy xz dim lower (by dsimp [A]; simp only [div_eq_mul_inv]; nlinarith only [hi 1,hi 2,hi 3])
  have col := R.column_pair 1 1
  simp only [div_eq_mul_inv,qdef,Fin.sum_univ_four,R.first,ite_true] at col
  have con : t*(q 1*(R.row 1 1)^2+q 2*(R.row 2 1)^2+q 3*(R.row 3 1)^2)<7/2 := by
    apply lt_of_mul_lt_mul_left (a:=t) _ tp.le
    nlinarith only [congrArg (t^2 * ·) col,congrArg ((d 1)^2 * ·) recip,dominance]
  obtain ⟨n,hn⟩ := R.determinant_integral 1
  have det := hn
  rw [Fin.prod_univ_four,R.first] at det
  have ⟨n0,h₁,h₂,h₃⟩ := pivotal_determinant_and_small_roots large
    (by nlinarith only [dim,sq_nonneg (d 2),sq_nonneg (d 3)] : d 1^2≤t^2) g₁.1 g₂.1 g₃.1 prod con det
  refine ⟨by rw [←hn,n0,Int.cast_zero],fun a ha => by
    fin_cases a <;> first | contradiction | exact h₁ | exact h₂ | exact h₃,fun a ha => ⟨?_,small a ha⟩,dominance⟩
  have g : q a < 1/2 := by fin_cases a <;> first | contradiction | exact g₁.2 | exact g₂.2 | exact g₃.2
  rw [←qdef,←one_div,div_lt_iff₀ (R.degree_pos _)] at g
  linarith

end CatLib.RankFour
