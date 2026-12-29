/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:41:38 +08:00
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Two orbits of length two and one fixed row

Numerical obstruction in the quadratic case of rank five. Orthogonality
against the fixed row determines a lower bound for the absolute sum of
the first two coordinates. It suffices to use integral norms, without
a bound on the conductor or enumeration of the possible quadratic fields.
-/

@[expose] public section
namespace CatLib.RankFive
set_option maxHeartbeats 600000

private theorem alternatives (m a b : ℤ) (mp : 0 < m) (norm : m^2 = 2 + 2*a^2 + b^2) :
    m - |b| ≥ 2 ∧ (m = 2 ∨ 4 ≤ m) := by
  have lt : |b| < m := by
    by_contra! h
    nlinarith only [sq_nonneg a, norm, sq_abs b, pow_le_pow_left₀ mp.le h 2]
  have gap : m - |b| ≥ 2 := by
    by_contra! h
    have t : m = |b| + 1 := by omega
    have e : 2 * a^2 + 2 = 2 * |b| + 1 := by
      rw [t] at norm
      nlinarith only [norm, sq_abs b]
    omega
  refine ⟨gap, ?_⟩
  have w := abs_nonneg b
  by_contra! h
  have t : m = 3 := by omega
  have u : |b| ≤ 1 := by omega
  have v : |a| ≤ 1 := by
    by_contra! ha
    rw [t] at norm
    nlinarith only [norm, sq_abs a, sq_nonneg b, show (2 : ℤ) ≤ |a| by omega]
  rw [t] at norm
  nlinarith only [norm,sq_abs a, sq_abs b, pow_le_pow_left₀ (abs_nonneg a) v 2,
    pow_le_pow_left₀ w u 2]

private theorem sum_lower {m a b y A B : ℝ}
    (mp : 0 < m) (ym : m^2*y^2 = 1) (gap : 2 ≤ m - |b|)
    (norm : m^2 = 2 + 2*a^2 + b^2) (dot : A + a*B + b*y = 0)
    (length : A^2 + B^2 = 1 - 2*y^2) : m - 1 ≤ m * |A| := by
  have p : (B - a*A)^2 = a^2 := by
    linear_combination (1+a^2)*length - (A+a*B-b*y)*dot - ym + y^2*norm
  have bnd : m + |b| ≤ 1 + a^2 := by
    nlinarith only [norm, sq_abs b,
      mul_nonneg (sub_nonneg.mpr gap) (add_nonneg mp.le (abs_nonneg b))]
  have my : m * |y| = 1 := by
    have e : (m * |y|)^2 = 1 := by rw [mul_pow, sq_abs, ym]
    nlinarith only [e, mul_nonneg mp.le (abs_nonneg y)]
  have l : a^2 ≤ (1+a^2)*|A| + |b| * |y| := by
    have s : (1+a^2)*A + b*y = -(a * (B - a*A)) := by linear_combination dot
    have t := abs_add_le ((1+a^2)*A) (b*y)
    have q : |B - a*A| = |a| := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ p with e|e <;> simp [e]
    rw [s, abs_neg, abs_mul, q, ← sq, sq_abs, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ 1 + a^2 by nlinarith)] at t
    exact t
  apply le_of_mul_le_mul_left _ (show 0 < 1 + a^2 by nlinarith)
  linarith only [bnd,mul_le_mul_of_nonneg_left l mp.le,congrArg (|b| * ·) my]

private theorem norm_upper {n : ℤ} {r y : ℝ} (h : (n:ℝ)*r = y^2) (yn : y ≠ 0) :
    r ≤ y^2 := by
  by_contra! l
  have hn : 0 < n := by
    have : 0 < (n:ℝ) := pos_of_mul_pos_left (h.symm ▸ sq_pos_of_ne_zero yn :
      0 < (n:ℝ)*r) ((sq_nonneg y).trans l.le)
    exact_mod_cast this
  have w : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith only [h,l,mul_nonneg (sub_nonneg.mpr w) ((sq_nonneg y).trans l.le)]

private theorem product_lower {n l : ℤ} {r s : ℝ}
    (prod : (n:ℝ)*r = 1/4) (prod' : (l:ℝ)*s = 1/4)
    (ortho : 2*r + 2*s + 1/4 = 0) (small : 4*r ≤ 1/4) : r ≤ -(1/24) := by
  have p : (n + 2) * (l + 2) = 4 := by
    have e : ((n:ℝ)+2)*(l+2) = 4 := by
      linear_combination 4*n*l*ortho - 8*l*prod - 8*n*prod'
    exact_mod_cast e
  have bound : |n + 2| ≤ 4 := by
    have t : n+2 ∣ (4:ℤ) := ⟨l+2,p.symm⟩
    exact Int.le_of_dvd (by decide) (by
      rcases le_total 0 (n+2) with e|e
      · rwa [abs_of_nonneg e]
      rwa [abs_of_nonpos e, neg_dvd])
  have lo : (-6:ℝ) ≤ n := by exact_mod_cast (show -6 ≤ n by rw [abs_le] at bound; omega)
  have hi : (n:ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by rw [abs_le] at bound; omega)
  rcases le_total 0 r with h|h
  · nlinarith only [prod,small,mul_nonneg (sub_nonneg.mpr hi) h]
  nlinarith only [prod,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) h]

private theorem first_pair {m a b n l : ℤ} {u v w x y : ℝ}
    (mp : 0 < m) (ym : (m:ℝ)^2*y^2 = 1)
    (norm : m^2 = 2 + 2*a^2 + b^2)
    (length : u^2 + v^2 + w^2 + x^2 + y^2 = 1)
    (ortho : 2*(u*v) + 2*(w*x) + y^2 = 0)
    (fixed : (u+v) + (a:ℝ)*(w+x) + b*y = 0)
    (prod : (n:ℝ)*(u*v) = y^2) (prod' : (l:ℝ)*(w*x) = (a:ℝ)^2*y^2)
    (ord : u^2 ≤ v^2) :
    2*(1-y^2) < 3*(u^2+v^2) + 2*(v^2-u^2) := by
  obtain ⟨g,h⟩ := alternatives m a b mp norm
  have mg : 2 ≤ (m:ℝ) - |(b:ℝ)| := by exact_mod_cast g
  have mn : (m:ℝ)^2 = 2 + 2*(a:ℝ)^2 + (b:ℝ)^2 := by exact_mod_cast norm
  have rr : (u+v)^2 + (w+x)^2 = 1 - 2*y^2 := by linarith only [ortho,length]
  have low := sum_lower (by exact_mod_cast mp) ym mg mn fixed rr
  have delta : v^2 - u^2 = |u+v| * |v-u| := by
    rw [← abs_mul, show (u+v)*(v-u) = v^2-u^2 by ring, abs_of_nonneg (sub_nonneg.mpr ord)]
  rcases h with e|e
  · subst m
    norm_num at ym mg mn low
    have bz : (b:ℝ) = 0 := by exact_mod_cast mg
    have ay : (a:ℝ)^2 = 1 := by rw [bz] at mn; linarith only [mn]
    have yy : y^2 = 1/4 := by linarith only [ym]
    have uv : (u+v)^2 = 1/4 := by
      have t : u+v = -(a:ℝ)*(w+x) := by rw [bz] at fixed; linarith only [fixed]
      have z : (u+v)^2 = (w+x)^2 := by rw [t,mul_pow,neg_sq,ay,one_mul]
      linarith only [z,yy,rr]
    rw [yy] at prod ortho
    rw [ay, yy, one_mul] at prod'
    have p := product_lower prod prod' ortho (by nlinarith only [uv, sq_nonneg (u-v)])
    have z : 1/2 < |v-u| := by
      nlinarith only [p,uv,sq_abs (v-u),abs_nonneg (v-u)]
    have d : 1/4 < v^2-u^2 := by
      rw [delta]
      nlinarith only [mul_pos (sub_pos.mpr z) (by norm_num : (0:ℝ)<1/2),
        mul_nonneg (show 0 ≤ |u+v| - 1/2 by linarith only [low]) (abs_nonneg (v-u))]
    linarith only [yy,p,d,uv]
  · have e' : (4:ℝ) ≤ m := by exact_mod_cast e
    have r : (3:ℝ)/4 ≤ |u+v| := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast mp)
      linarith only [e', low]
    have s : 9/16 ≤ (u+v)^2 := by nlinarith only [r,sq_abs (u+v)]
    have yy : y^2 ≤ 1/16 := by
      nlinarith only [ym,mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (show (0:ℝ) ≤ 4 by norm_num) e' 2) (sq_nonneg y)]
    have p := norm_upper prod (by intro hy; rw [hy] at ym; norm_num at ym)
    have t : 1/2 ≤ |v-u| := by
      nlinarith only [s,p,yy,sq_abs (v-u),abs_nonneg (v-u)]
    have d : 3/8 ≤ v^2-u^2 := by
      rw [delta]
      linarith only [mul_le_mul r t (by norm_num) (abs_nonneg _)]
    linarith only [s,p,yy,d,sq_nonneg y]

private theorem ratio_gap {α β : ℝ} {t d : ℤ} (pos : 0 < α) (pos' : 0 < β) (lt : α < 1)
    (tr : (t:ℝ) = α + β) (norm : (d:ℝ) = α * β) : 3 ≤ α + β ∧ 2 ≤ β - α := by
  have dp : 0 < d := by exact_mod_cast (norm.symm ▸ mul_pos pos pos' : 0 < (d:ℝ))
  have dd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hi : 1 < β := by nlinarith only [norm,dd,mul_pos (sub_pos.mpr lt) pos']
  have e : (d:ℝ) + 1 < t := by nlinarith only [tr,norm,mul_pos (sub_pos.mpr lt) (sub_pos.mpr hi)]
  have h : d + 1 < t := by exact_mod_cast e
  have h' : (d:ℝ) + 2 ≤ t := by exact_mod_cast (show d+2 ≤ t by omega)
  exact ⟨by linarith only [h',dd,tr], by nlinarith only [tr,norm,lt,hi,h',sq_nonneg (α + β - 2)]⟩

/-- With a positive conjugate ratio below one, the first two Perron
weights leave too little room for the integral fixed row. -/
theorem two_pair_mass_impossible {m a b n l t d : ℤ} {u v w x y α β : ℝ}
    (mp : 0 < m) (ym : (m:ℝ)^2*y^2 = 1) (norm : m^2 = 2 + 2*a^2 + b^2)
    (length : u^2 + v^2 + w^2 + x^2 + y^2 = 1)
    (ortho : 2*(u*v) + 2*(w*x) + y^2 = 0)
    (fixed : (u+v) + (a:ℝ)*(w+x) + b*y = 0)
    (prod : (n:ℝ)*(u*v) = y^2) (prod' : (l:ℝ)*(w*x) = (a:ℝ)^2*y^2)
    (ord : u^2 ≤ v^2) (pos : 0 < α) (pos' : 0 < β) (lt : α < 1)
    (tr : (t:ℝ) = α + β) (np : (d:ℝ) = α * β)
    (mass : α*u^2 + β*v^2 ≤ 1-y^2) : False := by
  have lower := first_pair mp ym norm length ortho fixed prod prod' ord
  obtain ⟨p,q⟩ := ratio_gap pos pos' lt tr np
  linarith only [lower,mass,mul_le_mul_of_nonneg_right p (add_nonneg (sq_nonneg u) (sq_nonneg v)),
    mul_le_mul_of_nonneg_right q (sub_nonneg.mpr ord)]

end CatLib.RankFive
