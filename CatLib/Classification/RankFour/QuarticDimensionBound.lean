/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:52:54 +08:00
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Trace and product comparisons for a quartic codegree field

Lemma 9.2, the completion of squares (9.3), and the two numerical
contradictions at the end of the quartic dimension bound.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds

def squareSum (a b c d : ℝ) : ℝ := a^2+b^2+c^2+d^2

def third (a b c d : ℝ) : ℝ := a*b*c+a*b*d+a*c*d+b*c*d

private theorem schur_three (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ (x+y+z)*(2*(x^2+y^2+z^2)-(x+y+z)^2)+9*x*y*z := by
  have least (a b c : ℝ) (hc : 0 ≤ c) (ca : c ≤ a) (cb : c ≤ b) :
      0 ≤ (a+b+c)*(2*(a^2+b^2+c^2)-(a+b+c)^2)+9*a*b*c := by
    nlinarith only [mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+b-c by linarith only [ca, cb, hc]),
      mul_nonneg (mul_nonneg hc (sub_nonneg.mpr ca)) (sub_nonneg.mpr cb)]
  rcases le_total x y with xy | yx
  · rcases le_total x z with xz | zx
    · nlinarith only [least y z x hx xy xz]
    · exact least x y z hz zx (zx.trans xy)
  · rcases le_total y z with yz | zy
    · nlinarith only [least x z y hy yx yz]
    · exact least x y z hz (zy.trans yx) zy

/-- Homogeneous four-variable Schur, with a,b the two smallest entries.
Merging them reduces it to the three-variable inequality. -/
theorem schur_four (a b c d : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (bd : b ≤ d) :
    (a+b+c+d)*((a+b+c+d)^2-2*squareSum a b c d) ≤ 9*third a b c d := by
  have hb := ha.trans ab
  have merge := schur_three (a+b) c d (add_nonneg ha hb) (hb.trans bc) (hb.trans bd)
  have diff := mul_nonneg (mul_nonneg ha hb)
    (show 0 ≤ 5*(c+d)-4*(a+b) by linarith only [ha,ab,bc,bd])
  unfold squareSum third
  nlinarith only [merge,diff]

private theorem three_amgm (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  have dif : 0 ≤ (a+b+c)^2-3*(a*b+a*c+b*c) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  nlinarith only [mul_nonneg (show 0 ≤ a+b+c by positivity) dif,
    mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (a-c)),
    mul_nonneg hc (sq_nonneg (a-b))]

private theorem shifted_product (a b c d : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (bd : b ≤ d)
    (hs : a+b+c+d = 1-4/150)
    (hw : squareSum a b c d ≤ 187/400-2/150+4/150^2) :
    1/(27*950) < (a+1/150)*(b+1/150)*(c+1/150)*(d+1/150) := by
  let e₂ := a*b+a*c+a*d+b*c+b*d+c*d
  have sum₂ : 2*e₂ = (a+b+c+d)^2 - squareSum a b c d := by dsimp [e₂,squareSum]; ring
  have sum₃ := schur_four a b c d ha ab bc bd
  have expand : (a+1/150)*(b+1/150)*(c+1/150)*(d+1/150) =
      a*b*c*d + (1/150)*third a b c d + (1/150)^2*e₂ + (1/150)^3*(a+b+c+d) + (1/150)^4 := by
    dsimp [e₂,third]
    ring
  rw [hs] at sum₂ sum₃ expand
  have prod := mul_nonneg (mul_nonneg (mul_nonneg ha (ha.trans ab)) (ha.trans (ab.trans bc))) (ha.trans (ab.trans bd))
  linarith only [prod,expand,sum₂,sum₃,hw]

/-- Lemma 9.2 once the reciprocal codegree rows have been obtained. The
square norm is s². Trace domination of the Casimirs gives the third-symmetric
inequality, and the signed induction measures give the 4/5 bound. -/
theorem outside_trace_bounds (d a b c r x y z : ℝ) (s : ℕ) (T : ℤ)
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (small : d ≤ 1/950) (dr : d ≤ r) (rx : r ≤ x) (xy : x ≤ y) (xz : x ≤ z)
    (ps : d+a+b+c = 1) (qs : r+x+y+z = 1) (sn : 0 < s)
    (prod : (s:ℝ)^2*(r*x*y*z) = d*a*b*c)
    (trace : (s:ℝ)^2*third r x y z ≤ third d a b c)
    (budget : squareSum d a b c + squareSum r x y z ≤ 4/5)
    (intTrace : (T:ℝ) = d/r+a/x+b/y+c/z) :
    (s = 1 ∨ s = 2) ∧ r < 1/150 ∧ 1/40 < x ∧ T ≤ 40 := by
  have A : 0 < r := hd.trans_le dr
  have B : 0 < x := A.trans_le rx
  have C : 0 < y := B.trans_le xy
  have D : 0 < z := B.trans_le xz
  have one : 1 ≤ (s:ℝ) := by exact_mod_cast sn
  have short : a+b+c ≤ 1 := by linarith only [ps, hd]
  have lo : 949/950 ≤ a+b+c := by linarith only [ps, small]
  have lo₂ := sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 949/950) (by positivity : 0 ≤ a+b+c) |>.mpr lo
  have hi₂ := (sq_le_sq₀ (by positivity : 0 ≤ a+b+c) zero_le_one).mpr short
  have hi₃ := pow_le_pow_left₀ (by positivity : 0 ≤ a+b+c) short 3
  norm_num at hi₃
  have abc : a*b*c ≤ 1/27 := by linarith only [three_amgm a b c ha.le hb.le hc.le,hi₃]
  have pairs : a*b+a*c+b*c ≤ 1/3 := by
    nlinarith only [hi₂,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  have e3 : third d a b c ≤ 1/27+1/(950*3) := by
    have m := mul_le_mul small pairs (by positivity) (by norm_num : (0:ℝ) ≤ 1/950)
    unfold third
    nlinarith only [abc,m]
  have ordinary : 133/400 ≤ squareSum d a b c := by
    unfold squareSum
    nlinarith only [lo₂,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),sq_nonneg d]
  have signed : squareSum r x y z ≤ 187/400 := by linarith only [budget,ordinary]
  have hprod : r*x*y*z ≤ 1/(27*950) := by
    have h1 : 1 ≤ (s:ℝ)^2 := by nlinarith only [one,sq_nonneg ((s:ℝ)-1)]
    have low := mul_le_mul_of_nonneg_right h1 (show 0 ≤ r*x*y*z by positivity)
    have high := mul_le_mul small abc (by positivity) (by norm_num : (0:ℝ) ≤ 1/950)
    nlinarith only [low,prod,high]
  have ratio : s = 1 ∨ s = 2 := by
    by_contra! fail
    have s3 : (3:ℝ) ≤ s := by exact_mod_cast (show 3 ≤ s by omega)
    have s9 : 9 ≤ (s:ℝ)^2 := by nlinarith only [s3,sq_nonneg ((s:ℝ)-3)]
    have Q := schur_four r x y z A.le rx xy xz
    rw [qs] at Q
    have positive : 0 ≤ third r x y z := by unfold third; positivity
    linarith only [mul_le_mul_of_nonneg_right s9 positive,Q,trace,e3, signed]
  have rsmall : r < 1/150 := by
    by_contra! big
    have shifted := shifted_product (r-1/150) (x-1/150) (y-1/150) (z-1/150)
      (sub_nonneg.mpr big) (by linarith only [rx]) (by linarith only [xy]) (by linarith only [xz])
      (by linarith only [qs]) (by unfold squareSum at signed ⊢; nlinarith only [signed,qs])
    simp only [sub_add_cancel] at shifted
    exact (not_lt_of_ge hprod) shifted
  have xmin : 1/40 < x := by
    by_contra! neg
    have lower : 1-1/150-1/40 ≤ y+z := by linarith only [qs,rsmall,neg]
    have ll := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1-1/150-1/40) (by positivity : 0 ≤ y+z)).mpr lower
    unfold squareSum at signed
    nlinarith only [ll,signed,sq_nonneg (y-z),sq_nonneg r,sq_nonneg x]
  have ratios (f e : ℝ) (hf : 0 ≤ f) (he : 1/40 < e) : f/e ≤ 40*f := by
    apply (div_le_iff₀ (by linarith only [he])).mpr
    nlinarith only [mul_nonneg hf (sub_nonneg.mpr he.le)]
  have dBound := (div_le_one A).mpr dr
  have trlt : (T:ℝ) < 41 := by
    linarith only [intTrace, dBound, ratios a x ha.le xmin, ratios b y hb.le (xmin.trans_le xy),
      ratios c z hc.le (xmin.trans_le xz),ps,hd]
  have less : T < 41 := by exact_mod_cast trlt
  exact ⟨ratio,rsmall,xmin,by omega⟩

/-- Shifting three coordinates by a common lower bound shows that their
product is minimized when all remaining mass is in one coordinate. -/
private theorem three_product (m x y z : ℝ) (hm : 0 ≤ m) (hx : m ≤ x) (hy : m ≤ y) (hz : m ≤ z) :
    m^2*(x+y+z-2*m) ≤ x*y*z := by
  have dx := sub_nonneg.mpr hx
  have dy := sub_nonneg.mpr hy
  have dz := sub_nonneg.mpr hz
  nlinarith only [mul_nonneg (mul_nonneg dx dy) dz, mul_nonneg (mul_nonneg hm dx) dy,
    mul_nonneg (mul_nonneg hm dy) dz, mul_nonneg (mul_nonneg hm dz) dx]

private theorem concentrated (m r x y z : ℝ) (hm : 0 ≤ m) (h : m ≤ r) (rx : r ≤ x)
    (xy : x ≤ y) (xz : x ≤ z) (sum : r+x+y+z = 1) : m^3*(1-3*m) ≤ r*x*y*z := by
  have tri := three_product m x y z hm (h.trans rx) (h.trans (rx.trans xy)) (h.trans (rx.trans xz))
  have a := mul_le_mul_of_nonneg_left tri (hm.trans h)
  have b := mul_nonneg (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr h))
    (show 0 ≤ x+y+z-3*m by linarith only [h,rx,xy,xz])
  rw [← sum]
  nlinarith only [a,b]

/-- Lemma 9.3 for the exceptional biquadratic field ℚ(√2,√5). The last two
inputs are Casimir trace domination and the integral unit coefficient of
ασ(α), for the involution pairing the first two embeddings. -/
theorem fixed_trace_bounds (d a b c r x y z : ℝ) (T : ℤ)
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (small : d ≤ 1/950) (dr : d ≤ r) (rx : r ≤ x) (xy : x ≤ y) (xz : x ≤ z)
    (ps : d+a+b+c = 1) (qs : r+x+y+z = 1)
    (prod : r*x*y*z ≤ d*a*b*c)
    (budget : 5*squareSum d a b c + 4*squareSum r x y z ≤ 15/4)
    (trace : 1/r+1/x+1/y+1/z ≤ 1/d+1/a+1/b+1/c)
    (pairing : 1 ≤ (d*a)*(1/r+1/x)+(b*c)*(1/y+1/z))
    (intTrace : (T:ℝ) = d/r+a/x+b/y+c/z) :
    r < 1/80 ∧ 1/16 < x ∧ T ≤ 16 := by
  have hR := hd.trans_le dr
  have hX := hR.trans_le rx
  have hY := hX.trans_le xy
  have hZ := hX.trans_le xz
  have a1 : a < 1 := by linarith only [ps,hd,hb,hc]
  have capProd : r*x*y*z ≤ 1/(27*950) := by
    have h3 := pow_le_pow_left₀ (show 0 ≤ a+b+c by positivity) (show a+b+c ≤ 1 by linarith only [ps,hd]) 3
    norm_num at h3
    have h1 : a*b*c ≤ 1/27 := by linarith only [three_amgm a b c ha.le hb.le hc.le,h3]
    nlinarith only [prod,mul_le_mul small h1 (by positivity) (by norm_num : (0:ℝ) ≤ 1/950)]
  have UV : d*a < b*c := by
    by_contra! H
    have h1 : r*x*y*z ≤ d^2 := by
      have hda : d*a ≤ d := by simpa using mul_le_mul_of_nonneg_left a1.le hd.le
      have hs := (sq_le_sq₀ (mul_nonneg hd.le ha.le) hd.le).mpr hda
      nlinarith only [prod,mul_le_mul_of_nonneg_left H (mul_nonneg hd.le ha.le),hs]
    have r90 : r < 1/90 := by
      by_contra! neg
      have m := concentrated (1/90) r x y z (by norm_num) neg rx xy xz qs
      nlinarith only [m,h1,(sq_le_sq₀ hd.le (by norm_num : (0:ℝ) ≤ 1/950)).mpr small]
    have qr := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 89/90) (show 0 ≤ x+y+z by positivity)).mpr
      (show 89/90 ≤ x+y+z by linarith only [r90,qs])
    have signed : (89/90)^2/3 ≤ squareSum r x y z := by
      unfold squareSum
      nlinarith only [qr,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z),sq_nonneg r]
    have u49 : squareSum d a b c < 49/100 := by linarith only [budget,signed]
    have pa := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 949/950) (show 0 ≤ a+b+c by positivity)).mpr
      (show 949/950 ≤ a+b+c by linarith only [small,ps])
    have bcsmall : b*c ≤ 1/950 := H.trans ((mul_le_of_le_one_right hd.le a1.le).trans small)
    unfold squareSum at u49
    nlinarith only [pa,bcsmall,u49,sq_nonneg (a-(b+c)),sq_nonneg d]
  have I : (d*a)*(1/d+1/a)+(b*c)*(1/b+1/c) = 1 := by
    calc
      _ = d+a+b+c := by field_simp; ring
      _ = _ := ps
  have opposite : 1/b+1/c ≤ 1/y+1/z := by
    by_contra! neg
    have g1 := mul_le_mul_of_nonneg_left trace (mul_nonneg hd.le ha.le)
    have g2 := mul_neg_of_pos_of_neg (sub_pos.mpr UV) (sub_neg.mpr neg)
    linarith only [I,pairing,g1,g2]
  have pair : 4*y*z ≤ (b+c)*(y+z) := by
    have comp : (y*z)*(b+c) ≤ (b*c)*(y+z) := by
      field_simp [hb.ne',hc.ne',hY.ne',hZ.ne'] at opposite
      linarith only [opposite]
    apply le_of_mul_le_mul_right _ (show 0 < b+c by positivity)
    nlinarith only [comp,mul_nonneg (sq_nonneg (b-c)) (show 0 ≤ y+z by positivity)]
  let S := r+x
  have sumBC : b+c = 1-d-a := by linarith only [ps]
  have sumYZ : y+z = 1-S := by dsimp [S]; linarith only [qs]
  have ordinary : d^2+a^2+(1-d-a)^2/2 ≤ squareSum d a b c := by
    rw [← sumBC]
    unfold squareSum
    nlinarith only [sq_nonneg (b-c)]
  have signed : S^2/2+(1-S)^2-(1-d-a)*(1-S)/2 ≤ squareSum r x y z := by
    rw [← sumBC, ← sumYZ]
    unfold squareSum S
    nlinarith only [sq_nonneg (r-x),pair]
  have poly : 21/5-32*S/5+88*S^2/15-2*d/3*(2*S+3) ≤ 15/4 := by
    nlinarith only [budget,ordinary,signed,sq_nonneg (-2*S+15*a+5*d-3),sq_nonneg d]
  have Smin : 3/40 < S := by
    by_contra! neg
    have f := mul_nonneg (sub_nonneg.mpr neg)
      (show 0 ≤ 32/5-88/15*(S+3/40) by linarith only [neg])
    have Spos : 0 < S := add_pos hR hX
    have g := mul_le_mul small (show 2*S+3 ≤ 2*(3/40)+3 by linarith only [neg])
      (by positivity) (by norm_num : (0:ℝ) ≤ 1/950)
    nlinarith only [f,g,poly]
  have r27 : r < 1/27 := by
    by_contra! neg
    have h := concentrated (1/27) r x y z (by norm_num) neg rx xy xz qs
    linarith only [h,capProd]
  have r80 : r < 1/80 := by
    by_contra! bad
    let v := 3/40-r
    have vx : v ≤ x := by change 3/40-r ≤ x; change 3/40 < r+x at Smin; linarith only [Smin]
    have vv : 0 ≤ v := by dsimp [v]; linarith only [r27]
    have tri := three_product v x y z vv vx (vx.trans xy) (vx.trans xz)
    have tt := mul_le_mul_of_nonneg_left tri hR.le
    rw [show x+y+z = 1-r by linarith only [qs]] at tt
    have lower : 1/20480 ≤ r*v^2 := by
      have curve := mul_nonneg (mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr r27.le))
        (show 0 ≤ 2*(3/40)-1/27-1/80-r by linarith only [r27])
      dsimp [v]
      nlinarith only [curve,bad]
    have psi : (1/20480)*(17/20) ≤ r*v^2*(1-r-2*v) := by
      apply mul_le_mul lower _ (by norm_num) (by positivity)
      dsimp [v]; linarith only [hR]
    nlinarith only [tt,psi,capProd]
  have xmin : 1/16 < x := by change 3/40 < r+x at Smin; linarith only [Smin,r80]
  have ratios (f e : ℝ) (hf : 0 ≤ f) (he : 1/16 < e) : f/e ≤ 16*f := by
    apply (div_le_iff₀ (by linarith only [he])).mpr
    nlinarith only [mul_nonneg hf (sub_nonneg.mpr he.le)]
  have less : (T:ℝ) < 17 := by
    linarith only [intTrace,(div_le_one hR).mpr dr,ratios a x ha.le xmin,ratios b y hb.le (xmin.trans_le xy),
      ratios c z hc.le (xmin.trans_le xz),hd,ps]
  have tz : T < 17 := by exact_mod_cast less
  exact ⟨r80,xmin,by omega⟩

/-- Completing the square in each non-identity embedding gives (9.3).
The four ordinary and signed reciprocal codegrees are p and q. -/
theorem weighted_square (p q α : Fin 4 → ℝ) (A B lam μ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (psum : ∑ i, p i = 1) (qsum : ∑ i, q i = 1) (ratio : ∀ i, p i = α i*q i) :
    2*lam*(1-p 0)+2*μ*(1-q 0)-
      (∑ i : Fin 3, (lam*α i.succ+μ)^2/(A*(α i.succ)^2+B)) ≤
        A*(∑ i, (p i)^2)+B*(∑ i, (q i)^2) := by
  have one (i : Fin 3) : 2*lam*p i.succ+2*μ*q i.succ-
        (lam*α i.succ+μ)^2/(A*(α i.succ)^2+B) ≤ A*(p i.succ)^2+B*(q i.succ)^2 := by
    rw [ratio i.succ]
    apply sub_le_iff_le_add.mpr
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg ((A*(α i.succ)^2+B)*q i.succ-(lam*α i.succ+μ))]
  have joined := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at joined
  rw [Fin.sum_univ_succ] at psum qsum
  rw [Fin.sum_univ_succ (fun i => (p i)^2), Fin.sum_univ_succ (fun i => (q i)^2)]
  linarith only [joined,congrArg (2*lam*·) psum,congrArg (2*μ*·) qsum,
    mul_nonneg hA.le (sq_nonneg (p 0)),mul_nonneg hB.le (sq_nonneg (q 0))]

/-- The two numerical contradictions at the end of Theorem 9.1. In each
row the arithmetic upper bound is the correction term of Lemma 9.4. -/
theorem quartic_cutoff_of_conjugate_estimate (p q α : Fin 4 → ℝ)
    (psum : ∑ i, p i = 1) (qsum : ∑ i, q i = 1) (ratio : ∀ i, p i = α i*q i)
    (caseBound :
      ((∑ i, (p i)^2)+(∑ i, (q i)^2) ≤ 4/5 ∧ q 0 < 1/150 ∧
        (∑ i : Fin 3, (1/3*α i.succ+1/2)^2/((α i.succ)^2+1)) < 17/20) ∨
      (5*(∑ i, (p i)^2)+4*(∑ i, (q i)^2) ≤ 15/4 ∧ q 0 < 1/80 ∧
        (∑ i : Fin 3, (α i.succ+3)^2/(5*(α i.succ)^2+4)) < 41/10)) :
    1/950 < p 0 := by
  rcases caseBound with ⟨budget,small,correction⟩ | ⟨budget,small,correction⟩
  · have h := weighted_square p q α 1 1 (1/3) (1/2) (by norm_num) (by norm_num) psum qsum ratio
    simp only [one_mul] at h
    linarith only [h,budget,small,correction]
  · have h := weighted_square p q α 5 4 1 3 (by norm_num) (by norm_num) psum qsum ratio
    simp only [one_mul] at h
    linarith only [h,budget,small,correction]

end CatLib.RankFour.QuarticBounds
