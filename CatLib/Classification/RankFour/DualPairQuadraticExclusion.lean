/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:14:13 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairCodegreeBounds

/-! # Terminal quadratic exclusions in rank-four spherical descent

The two residual signed presentations have codegree three or four.
For positive near-group multiplicity, the two exceptional traces would
make the square of an integer congruent to six modulo nine.
-/

@[expose] public section
namespace CatLib.RankFour

/-- The trace of an element with positive norm increases past its geometric mean. -/
private theorem trace_increasing (k x y : ℝ) (hx : 0 < x) (hxy : x < y) (hk : k ≤ x^2) :
    x + k/x < y + k/y := by
  have hy : 0 < y := hx.trans hxy
  have h : 0 < x*y-k := by nlinarith only [mul_pos hx (sub_pos.mpr hxy),hk]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ x*y by positivity)
  field_simp [hx.ne',hy.ne']
  nlinarith only [mul_pos (sub_pos.mpr hxy) h]

/-- The signed codegree-four case would require a positive norm-one unit
strictly between one and five halves, whose trace could not be integral. -/
theorem dualPair_codegree_four_excluded {w s : ℝ} {m z : ℤ} (mpos : 0 < m)
    (wr : 0 < w) (dim : w^2 = 1+2*(m:ℝ)*w) (unit : 1 < s)
    (size : s < 2+2/w^2) (tr : (z:ℝ) = s+1/s) : False := by
  have ge : 1 ≤ (m:ℝ) := by exact_mod_cast mpos
  have w₂ : 2 < w := by
    by_contra! h
    nlinarith only [dim,mul_nonneg (sub_nonneg.mpr ge) wr.le,mul_nonneg (sub_nonneg.mpr h) wr.le]
  have w₄ : 4 < w^2 := by nlinarith only [mul_pos (sub_pos.mpr w₂) (show 0 < w+2 by linarith)]
  have cut : s < 5/2 := by
    have := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<4) w₄
    linarith only [this,size]
  have lo := trace_increasing 1 1 s (by norm_num) unit (by norm_num)
  have hi := trace_increasing 1 s (5/2) (by linarith) cut (by nlinarith only [unit,sq_nonneg (s-1)])
  norm_num at lo hi tr
  rw [← tr] at lo hi
  have zl : 2 < z := by exact_mod_cast lo
  have zh : (z:ℝ) < 3 := by linarith only [hi]
  exact (show ¬(2 < z ∧ z < 3) by omega) ⟨zl,by exact_mod_cast zh⟩

private theorem square_mod_nine (x : ℤ) : x^2%9 ≠ 6 := by
  rw [sq,Int.mul_emod]
  have lo := Int.emod_nonneg x (by decide : (9:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0:ℤ)<9)
  generalize x%9=y at *
  interval_cases y <;> decide

/-- A positive signed near-group coefficient is a multiple of three by
integrality of the norm of E/3. Both remaining unit traces violate the
quadratic discriminant square condition modulo nine. -/
theorem dualPair_codegree_three_positive_excluded {v s : ℝ} {m k z n y : ℤ}
    (mpos : 0 < m) (norm : m^2+12 = 3*n)
    (vr : 0 < v) (dim : v^2 = 3+(m:ℝ)*v)
    (kk : k = 1 ∨ k = 2) (size : (k:ℝ) < s) (upper : s < 3+9/v^2)
    (tr : (z:ℝ) = s+(k:ℝ)/s)
    (discr : y^2 = (m^2+12)*(z^2-4*k)) : False := by
  have mp : m%3 = 0 := by
    have h : m^2%3 = 0 := by omega
    rw [sq,Int.mul_emod] at h
    rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with a|a|a <;> simp_all
  have mr : 3 ≤ (m:ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
  have big : 7/2 < v := by
    by_contra! no
    have v₃ : 3 < v := by
      by_contra! h
      nlinarith only [dim,mul_nonneg (sub_nonneg.mpr mr) vr.le,mul_nonneg (sub_nonneg.mpr h) vr.le]
    nlinarith only [dim, mul_nonneg (sub_nonneg.mpr mr) vr.le,
      mul_nonneg (sub_nonneg.mpr no) (sub_nonneg.mpr v₃.le),no]
  have v₂ : 27/2 < v^2 := by nlinarith only [dim, big, mul_nonneg (sub_nonneg.mpr mr) vr.le]
  have bound : s < 11/3 := by
    have := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<9) (by norm_num : (0:ℝ)<27/2) v₂
    linarith only [this,upper]
  have rm : (m^2+12)%9=3 := by
    obtain ⟨p,rfl⟩ := Int.dvd_of_emod_eq_zero mp
    have eq : (3*p)^2+12 = 9*(p^2+1)+3 := by ring
    rw [eq]; omega
  have sq := square_mod_nine y
  rcases kk with rfl|rfl
  · norm_num at size tr discr
    have low := trace_increasing 1 1 s (by norm_num) size (by norm_num)
    have high := trace_increasing 1 s (11/3) (by linarith) bound (by nlinarith only [size,sq_nonneg (s-1)])
    norm_num at low high
    rw [← tr] at low high
    have lo : 2 < z := by exact_mod_cast low
    have hi : (z:ℝ) < 4 := by linarith only [high]
    have zi : z < 4 := by exact_mod_cast hi
    have e : z = 3 := by omega
    rw [e] at discr
    apply sq
    rw [discr,Int.mul_emod,rm]
    decide
  · norm_num at size tr discr
    have low := trace_increasing 2 2 s (by norm_num) size (by norm_num)
    have high := trace_increasing 2 s (11/3) (by linarith) bound (by nlinarith only [size,sq_nonneg (s-1)])
    norm_num at low high
    rw [← tr] at low high
    have lo : 3 < z := by exact_mod_cast low
    have hi : (z:ℝ) < 5 := by linarith only [high]
    have zi : z < 5 := by exact_mod_cast hi
    have e : z = 4 := by omega
    rw [e] at discr
    apply sq
    rw [discr,Int.mul_emod,rm]
    decide

/-- When the signed codegree is six in both embeddings, the unsigned
discriminant is zero or negative. -/
theorem dualPair_codegree_three_zero_excluded {D D' : ℝ} {f k z n : ℤ}
    (distinct : D ≠ D') (hf : 3 ≤ f)
    (par : f%8=3) (kk : k=1 ∨ k=2) (norm : (n:ℝ)=D*D') (ratio : k*n=36)
    (trace : (z:ℝ) = D+D') (recip : (z:ℤ)*f = n*(f-2)) : False := by
  have nn : n=18 ∨ n=36 := by rcases kk with rfl|rfl <;> omega
  have dvd : f ∣ 2*n := ⟨n-z,by linear_combination recip⟩
  have num : f ∣ 72 := by
    rcases nn with e|e <;> rw [e] at dvd
    · exact dvd.trans (by decide : (2:ℤ)*18 ∣ 72)
    · exact dvd
  have hi := Int.le_of_dvd (by decide : (0:ℤ)<72) num
  have three : f=3 := by
    interval_cases f <;> norm_num at *
  rw [three] at recip
  rcases nn with rfl|rfl
  · have zz : z=6 := by omega
    rw [zz] at trace
    norm_num at norm trace
    nlinarith only [sq_nonneg (D-D'),norm,congrArg (·^2) trace]
  · have zz : z=12 := by omega
    rw [zz] at trace
    norm_num at norm trace
    apply distinct
    nlinarith only [sq_nonneg (D-D'),norm,congrArg (·^2) trace]

end CatLib.RankFour
