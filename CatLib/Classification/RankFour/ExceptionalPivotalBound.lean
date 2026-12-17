/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:59:47 +08:00
-/
module

public import Mathlib.Tactic

/-! # The exceptional self-dual pivotal size bound

The variables a,b,c,d are the reciprocals of D,D′,H,H′.
The quotient H/D and its conjugate have positive integral norm and
integral trace. The trace forces the second quotient above two.
-/

@[expose] public section
namespace CatLib.RankFour

/-- The first spherical moment excludes D ≥ 576 for the two distinct
quadratic character orbits. -/
theorem exceptional_reciprocal_bound {a b c d : ℝ}
    (ha : 0<a) (_hb : 0<b) (hc : 0<c) (hd : 0<d)
    (blt : b<1) (ac : a<c) (cd : c≤d) (norm : c*d≤a*b)
    (trace : ∃ n : ℤ, (n:ℝ)=a/c+b/d) (recip : a+b+c+d=1)
    (moment : a^2+b^2+c^2+d^2≤1/2+c/2) : 1/576<a := by
  by_contra! small
  let u := a/c
  let v := b/d
  have up : 0<u := div_pos ha hc
  have lt : u<1 := (div_lt_one hc).mpr ac
  have uv : 1≤u*v := by
    dsimp only [u,v]; rw [div_mul_div_comm]; exact (one_le_div (mul_pos hc hd)).mpr norm
  have tv : 2<u+v := by
    by_contra! bad
    nlinarith only [uv,mul_le_mul_of_nonneg_left bad up.le,sq_pos_of_ne_zero (sub_ne_zero.mpr lt.ne)]
  obtain ⟨n,hn⟩ := trace
  change (n:ℝ)=u+v at hn
  have nlarge : (2:ℤ)<n := by exact_mod_cast (hn ▸ tv)
  have three : (3:ℝ)≤n := by exact_mod_cast (show 3≤n by omega)
  have vt : 2<v := by linarith only [lt,three,hn]
  have bgt : 2*d<b := (lt_div_iff₀ hd).mp vt
  have ab : a*b<a := by simpa using mul_lt_mul_of_pos_left blt ha
  have csmall : c<1/24 := by
    by_contra! bad
    nlinarith only [norm,ab,small,mul_le_mul_of_nonneg_left cd hc.le,
      sq_le_sq₀ (by norm_num : (0:ℝ)≤1/24) hc.le |>.mpr bad]
  have p : 5/8<a+b := by linarith only [recip,bgt,csmall,ha]
  have w : a^2+b^2+c^2+d^2-1/2=2*(a+b-1/2)^2-2*a*b-2*c*d :=
    by linear_combination (c+d-a-b+1)*recip
  have sq : (1/8:ℝ)^2<(a+b-1/2)^2 :=
    (sq_lt_sq₀ (by norm_num) (by linarith only [p])).mpr (by linarith only [p])
  linarith only [w,sq,norm,ab,small,csmall,moment]

end CatLib.RankFour
