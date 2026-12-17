/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:26:53 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicMomentReduction

/-! # The trace of a ratio of large cubic codegrees

Once the rational codegrees and cubic norms agree, the six prescribed
moments suffice for the cutoff at one thousand. The sum of the two
non-leading ratios is controlled by the sum of their two variances.
This avoids an assumption about the conductor of the cyclic cubic field. -/
@[expose] public section
namespace CatLib.RankFour

/-- Put the largest signed conjugate opposite the Perron codegree. If the
Perron codegree is at least one thousand, the three corresponding positive
ratios have sum strictly below four. -/
theorem cubic_large_ratio_sum {p x y a b c d : ℝ}
    (small : p=1/3 ∨ p=1/4) (px : 0<x) (py : 0<y) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d)
    (large : x≤1/1000) (lead : x≤y) (least : y≤c ∧ y≤d)
    (ordinary : x+a+b=1-p) (signed : y+c+d=1-p) (norm : x*a*b=y*c*d)
    (lower : (1-p)^2/2≤x^2+a^2+b^2)
    (moment : (3/2)*((p^2+x^2+a^2+b^2)+(p^2+y^2+c^2+d^2))+2*(p-2*p^2)≤9/7) :
    x/y+a/c+b/d<4 := by
  have ps : 2/3≤1-p ∧ 1-p≤3/4 := by rcases small with rfl|rfl <;> norm_num
  have ab : a*b≤9/64 := by
    have h : a+b≤3/4 := by linarith only [ordinary,ps.2,px]
    nlinarith only [sq_nonneg (a-b),sq_le_sq₀ (show 0≤a+b by positivity) (by norm_num : (0:ℝ)≤3/4) |>.mpr h]
  have product : y*c*d≤9/64000 := by
    rw [←norm,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ab px.le).trans (by nlinarith only [large])
  have coarse : y≤3/50 := by
    by_contra! h
    have t : (3/50:ℝ)^3<y*c*d := by
      rw [pow_succ,pow_two]
      have left : (3/50:ℝ)*(3/50)<y*c := (mul_lt_mul_of_pos_right h (by norm_num)).trans_le
        (mul_le_mul_of_nonneg_left (h.le.trans least.1) py.le)
      exact (mul_lt_mul_of_pos_right left (by norm_num)).trans_le
        (mul_le_mul_of_nonneg_left (h.le.trans least.2) (by positivity))
    linarith only [product,t]
  have square : c^2+d^2≤29/100 := by
    rcases small with rfl|rfl <;> nlinarith only [moment,lower,sq_nonneg y]
  have cd : 3/80≤c*d := by
    have h : 91/150≤c+d := by linarith only [ps.1,signed,coarse]
    nlinarith only [square,(sq_le_sq₀ (by norm_num : (0:ℝ)≤91/150) (by positivity : 0≤c+d)).mpr h]
  have tight : y≤1/250 := by
    have h := mul_le_mul_of_nonneg_left cd py.le
    nlinarith only [h,product]
  have variance : (a-b)^2+(c-d)^2<1/10 := by
    have loX : 1-p-1/1000≤a+b := by linarith only [ordinary,large]
    have loY : 1-p-1/250≤c+d := by linarith only [signed,tight]
    have x2 := (sq_le_sq₀ (show 0≤1-p-1/1000 by linarith only [ps.1]) (by positivity : 0≤a+b)).mpr loX
    have y2 := (sq_le_sq₀ (show 0≤1-p-1/250 by linarith only [ps.1]) (by positivity : 0≤c+d)).mpr loY
    rcases small with rfl|rfl <;> nlinarith only [moment,x2,y2,sq_nonneg x,sq_nonneg y]
  have gap : 41/100<3*(c+d)^2-2*(a+b)*(c+d) := by
    have lowerY : 1-p-1/250≤c+d := by linarith only [signed,tight]
    have upperX : a+b≤1-p := by linarith only [ordinary,px]
    have upperY : c+d≤1-p := by linarith only [signed,py]
    have low := (sq_le_sq₀ (show 0≤1-p-1/250 by linarith only [ps.1]) (by positivity : 0≤c+d)).mpr lowerY
    have high := mul_le_mul upperX upperY (by positivity) (by linarith only [ps.1])
    rcases small with rfl|rfl <;> nlinarith only [low,high]
  have tail : a/c+b/d<3 := by
    rw [div_add_div _ _ pc.ne' pd.ne']
    apply (div_lt_iff₀ (mul_pos pc pd)).mpr
    nlinarith only [gap,variance,sq_nonneg ((a-b)+(c-d)),sq_nonneg (a-b)]
  linarith only [tail,(div_le_one py).mpr lead]

/-- A positive norm-one triple with a component strictly below one
has trace strictly bigger than three. -/
theorem cubic_unit_trace_strict {r s t : ℝ} (rp : 0<r) (sp : 0<s) (tp : 0<t)
    (strict : r<1) (norm : r*s*t=1) : 3<r+s+t := by
  by_contra! low
  have a : s+t≤3-r := by linarith only [low]
  have q := (sq_le_sq₀ (show 0≤s+t by positivity) (show 0≤3-r by linarith only [strict])).mpr a
  have h : 4*s*t≤(3-r)^2 := by nlinarith only [q,sq_nonneg (s-t)]
  have gap : 0<(1-r)^2*(4-r) := mul_pos (sq_pos_of_pos (sub_pos.mpr strict)) (by linarith only [strict])
  nlinarith only [norm,mul_le_mul_of_nonneg_left h rp.le,gap]

/-- The aligned pair of inverse spectra from a nonspherical category
cannot satisfy the integral unit trace. -/
theorem cubic_large_spectra_obstruct (p : ℝ) (x y : Fin 3→ℝ) (small : p=1/3 ∨ p=1/4)
    (xp : ∀ i,0<x i) (yp : ∀ i,0<y i) (large : x 0≤1/1000) (strict : x 0<y 0)
    (least : ∀ i,y 0≤y i) (xs : p+(∑ i,x i)=1) (ys : p+(∑ i,y i)=1)
    (norm : (∏ i,x i)=∏ i,y i) (lower : (1-p)^2/2≤∑ i,x i^2)
    (moment : (3/2)*((p^2+∑ i,x i^2)+(p^2+∑ i,y i^2))+2*(p-2*p^2)≤9/7)
    (integral : ∃ z:ℤ,(z:ℝ)=∑ i,x i/y i) : False := by
  obtain ⟨z,hz⟩ := integral
  simp only [Fin.sum_univ_three] at xs ys lower moment hz
  rw [Fin.prod_univ_three,Fin.prod_univ_three] at norm
  have hi := cubic_large_ratio_sum small (xp 0) (yp 0) (xp 1) (xp 2) (yp 1) (yp 2)
    large strict.le ⟨least 1,least 2⟩ (by linarith only [xs]) (by linarith only [ys]) norm lower (by linarith only [moment])
  have prod : x 0/y 0*(x 1/y 1)*(x 2/y 2)=1 := by
    rw [div_mul_div_comm,div_mul_div_comm,norm,div_self (mul_ne_zero (mul_ne_zero (yp 0).ne' (yp 1).ne') (yp 2).ne')]
  have lo := cubic_unit_trace_strict (div_pos (xp 0) (yp 0)) (div_pos (xp 1) (yp 1))
    (div_pos (xp 2) (yp 2)) ((div_lt_one (yp 0)).mpr strict) prod
  have zl : (3:ℤ)<z := by exact_mod_cast (show (3:ℝ)<z by linarith only [lo,hz])
  have zh : z<(4:ℤ) := by exact_mod_cast (show (z:ℝ)<4 by linarith only [hi,hz])
  omega

end CatLib.RankFour
