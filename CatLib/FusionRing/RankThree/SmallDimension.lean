/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankThree.WeakIntegrality
import Mathlib.Tactic

/-! # A sharp finite-dimension range for the rank-three based rings -/

@[expose] public section

namespace CatLib.RankThree

/-- Global FP dimension of the near-group based ring with multiplicity three. -/
noncomputable def dimensionCutoff : ℝ := (17 + 3 * Real.sqrt 17) / 2

theorem fourteen_lt_dimensionCutoff : 14 < dimensionCutoff := by
  have h : (4 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold dimensionCutoff
  linarith only [h]

/-- Global dimension of the even E₆ row. -/
theorem evenE6_globalFPDim : (selfDualTable 1 0 2 0).globalFPDim = 6+2*Real.sqrt 3 := by
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [near_group_globalFPDim 2 (1+Real.sqrt 3) (by positivity) (by push_cast; nlinarith only [root])]
  nlinarith only [root]

theorem evenE6_globalFPDim_bounds :
    47/5 < (selfDualTable 1 0 2 0).globalFPDim ∧ (selfDualTable 1 0 2 0).globalFPDim < 10 := by
  rw [evenE6_globalFPDim]
  have lo : (17/10 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith only [lo,hi]

/-- Rational isolation of the global dimension of the even SU(2)₅ row. -/
theorem evenSU2Five_globalFPDim_bounds :
    9 < (selfDualTable 1 1 1 0).globalFPDim ∧ (selfDualTable 1 1 1 0).globalFPDim < 47/5 := by
  let p : Parameters := ⟨1,1,1,0,by decide⟩
  let x := p.dimension 1
  let y := p.dimension 2
  have hx : 0 < x := p.dimension_character.positive 1
  have hy : 0 < y := p.dimension_character.positive 2
  obtain ⟨hxx,hyy,hxy,hD⟩ := p.dimension_equations
  change x^2 = 1+(1 : ℕ)*x+(1 : ℕ)*y at hxx
  change y^2 = 1+(1 : ℕ)*x+(0 : ℕ)*y at hyy
  change x*y = (1 : ℕ)*x+(1 : ℕ)*y at hxy
  change (selfDualTable 1 1 1 0).globalFPDim = 1+x^2+y^2 at hD
  simp at hxx hyy hxy
  have polynomial : y^3-y^2-2*y+1 = 0 := by
    linear_combination (y-1)*hyy + hxy
  have factor (a : ℝ) :
      (y-a)*(y^2+(a-1)*y+(a^2-a-2)) = -(a^3-a^2-2*a+1) := by
    linear_combination polynomial
  have lower : 9/5 < y := by
    have q := factor (9/5)
    have hpos : 0 < (y-9/5)*(y^2+(9/5-1)*y+((9/5)^2-9/5-2)) := by rw [q]; norm_num
    exact lt_of_sub_pos (pos_of_mul_pos_left hpos (by nlinarith only [hyy,hx,hy]))
  have upper : y < 181/100 := by
    have q := factor (181/100)
    have hneg : (y-181/100)*(y^2+(181/100-1)*y+((181/100)^2-181/100-2)) < 0 := by rw [q]; norm_num
    exact lt_of_sub_neg (neg_of_mul_neg_left hneg (by nlinarith only [hyy,hx,hy]))
  rw [hD]
  constructor
  · nlinarith only [hxx,hyy,lower,mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 9/5) lower]
  · nlinarith only [hxx,hyy,upper,mul_self_lt_mul_self hy.le upper]

private theorem dimensionCutoff_lt_fifteen : dimensionCutoff < 15 := by
  unfold dimensionCutoff
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), sq_nonneg (Real.sqrt 17-4)]

private theorem near_group_small (m : ℕ) {x : ℝ} (hx : 0 < x)
    (hxx : x^2 = 2+m*x) (hD : 2+x^2 < dimensionCutoff) : m ≤ 2 := by
  by_contra! hm
  let r := (3+Real.sqrt 17)/2
  have root : r^2 = 2+3*r := by
    dsimp [r]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
  have cutoff : dimensionCutoff = 2+r^2 := by
    rw [root]
    unfold dimensionCutoff r
    ring
  have hs : (3 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have pos : 0 < x+r-3 := by dsimp [r]; linarith
  have lower : 0 ≤ (x-r)*(x+r-3) := by
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith only [hxx, root, mul_nonneg (sub_nonneg.mpr hm') hx.le]
  have hxr := nonneg_of_mul_nonneg_left lower pos
  rw [cutoff] at hD
  nlinarith only [hD, mul_nonneg hxr (show 0 ≤ x+r by dsimp [r]; positivity)]

private theorem mixed_small (k l : ℕ) (hk : 0 < k) (hl : 0 < l) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x*y = k*x+l*y)
    (hD : 1+x^2+y^2 < dimensionCutoff) : k = 1 ∧ l = 1 := by
  by_contra! hc
  have hsum : (3 : ℝ) ≤ (k : ℝ)+l := by exact_mod_cast (show 3 ≤ k+l by omega)
  have hprod : (2 : ℝ) ≤ (k : ℝ)*l := by
    exact_mod_cast (show 2 ≤ k*l by
      rcases (show 2 ≤ k ∨ 2 ≤ l by omega) with h | h
      · simpa using Nat.mul_le_mul h hl
      · simpa using Nat.mul_le_mul hk h)
  have hx' : 0 < x-l := by
    apply pos_of_mul_pos_left (b := y) _ hy.le
    nlinarith only [hxy, mul_pos (by exact_mod_cast hk : 0 < (k : ℝ)) hx]
  have hy' : 0 < y-k := by
    apply pos_of_mul_pos_left (b := x) _ hx.le
    nlinarith only [hxy, mul_pos (by exact_mod_cast hl : 0 < (l : ℝ)) hy]
  have lt : x+y < 11/2 := by
    by_contra! h
    nlinarith only [hD.trans dimensionCutoff_lt_fifteen, sq_nonneg (x-y),
      mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 11/2) h]
  have hlt : x-l+(y-k) < 5/2 := by linarith
  have sqbound := mul_self_lt_mul_self (add_pos hx' hy').le hlt
  nlinarith only [sqbound, sq_nonneg ((x-l)-(y-k)), hprod, hxy]

/-- Below the first excluded near-group dimension, the self-dual tables
are precisely among the four self-dual rows of the classification. -/
theorem Parameters.coefficients_below_cutoff (p : Parameters)
    (hD : (selfDualTable p.k p.l p.m p.n).globalFPDim < dimensionCutoff) :
    (p.k = 1 ∧ p.l = 0 ∧ p.n = 0 ∧ p.m ≤ 2) ∨
    (p.l = 1 ∧ p.k = 0 ∧ p.m = 0 ∧ p.n ≤ 2) ∨
    (p.k = 1 ∧ p.l = 1 ∧ p.m + p.n = 1) := by
  obtain ⟨hxx,hyy,hxy,hglobal⟩ := p.dimension_equations
  rw [hglobal] at hD
  have near (x y : ℝ) (m : ℕ) (hx : 0 < x)
      (hxx : x^2 = 1+m*x+y) (hxy : x*y = x) (hD : 1+x^2+y^2 < dimensionCutoff) : m ≤ 2 := by
    have y1 : y = 1 := (mul_eq_left₀ hx.ne').mp hxy
    subst y
    apply near_group_small m hx _ _ <;> linarith
  have hp := p.dimension_character.positive
  by_cases hl : p.l = 0
  · obtain ⟨hk, hn⟩ := p.near_group hl
    exact Or.inl ⟨hk,hl,hn,near _ _ _ (hp 1) (by simpa [hk] using hxx)
      (by simpa [hk,hl] using hxy) hD⟩
  by_cases hk : p.k = 0
  · obtain ⟨hl',hm⟩ := p.swap.near_group hk
    change p.l = 1 at hl'
    change p.m = 0 at hm
    exact Or.inr (Or.inl ⟨hl',hk,hm,near (p.dimension 2) (p.dimension 1) p.n (hp 2)
      (by simpa [hl',add_comm,add_left_comm,add_assoc] using hyy)
      (by simpa [hk,hl',mul_comm] using hxy) (by linarith only [hD])⟩)
  obtain ⟨hk',hl'⟩ := mixed_small p.k p.l (by omega) (by omega) (hp 1) (hp 2) hxy hD
  have ha := p.assoc
  simp [hk',hl'] at ha
  exact Or.inr (Or.inr ⟨hk',hl',by omega⟩)

/-- The bound is attained by the first omitted near-group based ring. -/
theorem near_group_three_globalFPDim : (selfDualTable 1 0 3 0).globalFPDim = dimensionCutoff := by
  let p : Parameters := ⟨1,0,3,0,by decide⟩
  have ⟨hxx,_,hxy,hD⟩ := p.dimension_equations
  let x := p.dimension 1
  let y := p.dimension 2
  change x*y = (1 : ℕ)*x+(0 : ℕ)*y at hxy
  simp at hxy
  have hy : y = 1 := (mul_eq_left₀ (p.dimension_character.positive 1).ne').mp hxy
  change x^2 = 1+(3 : ℕ)*x+(1 : ℕ)*y at hxx
  rw [hy] at hxx
  norm_num at hxx
  have hx := p.dimension_character.positive 1
  change (selfDualTable 1 0 3 0).globalFPDim = 1+x^2+y^2 at hD
  rw [hD,hy]
  unfold dimensionCutoff
  have hx' : 0 < 2*x-3 := by
    by_contra! h
    nlinarith only [hxx, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x from hx.le) h]
  have root : Real.sqrt 17 = 2*x-3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) hx'.le).mpr
    nlinarith only [hxx]
  rw [root]
  nlinarith only [hxx]

end CatLib.RankThree
