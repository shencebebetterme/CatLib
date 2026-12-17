/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic

/-! # The quadratic norm comparison in Ostrik's spherical descent

The two global dimensions in the equal-norm branch differ by a totally
positive quadratic unit. Its trace and the trace of the quotient of the
signed dimension by its conjugate give the required separation directly.
-/

@[expose] public section
namespace CatLib.RankThree

/-- Two norm-one totally positive quadratic units larger than one, each with
integral trace, force a factor of at least two between the positive traces of
the associated global dimensions. -/
theorem quadratic_unit_separation {t s : ℝ} (ht : 1 < t) (hs : 1 < s)
    (T S : ℤ) (hT : (T : ℝ) = t + t⁻¹) (hS : (S : ℝ) = s + s⁻¹) :
    2*(s+1) ≤ t*s + t⁻¹ := by
  have gap {a : ℝ} {z : ℤ} (ha : 1 < a) (hz : (z : ℝ) = a+a⁻¹) :
      2 ≤ a ∧ 0 ≤ a^2-3*a+1 := by
    have pa : 0 < a := by linarith
    have e : (z : ℝ)*a = a^2+1 := by rw [hz,add_mul,inv_mul_cancel₀ pa.ne']; ring
    have zbig : 2 < (z : ℝ) := by
      by_contra! h
      nlinarith only [e,mul_le_mul_of_nonneg_right h pa.le,sq_pos_of_pos (sub_pos.mpr ha)]
    have lower : (3 : ℝ) ≤ z := by exact_mod_cast (show 3 ≤ z by exact_mod_cast zbig : 3 ≤ z)
    have discr : 0 ≤ a^2-3*a+1 := by nlinarith only [e,mul_le_mul_of_nonneg_right lower pa.le]
    refine ⟨?_,discr⟩
    by_contra! small
    nlinarith only [discr,mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr small)]
  obtain ⟨twoT,discT⟩ := gap ht hT
  obtain ⟨twoS,discS⟩ := gap hs hS
  have pos : 0 < t := by linarith
  apply le_of_mul_le_mul_right (a := t) _ pos
  rw [add_mul,inv_mul_cancel₀ pos.ne']
  rcases le_total t s with h | h
  · nlinarith only [mul_nonneg (by linarith : 0 ≤ t+1) discT,
      mul_nonneg (mul_nonneg pos.le (sub_nonneg.mpr twoT)) (sub_nonneg.mpr h)]
  · have slope : 0 ≤ s*(t+s-2)-2 := by
      nlinarith only [twoS,mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ t+s-4)]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ s+1) discS,
      mul_nonneg (sub_nonneg.mpr h) slope]

/-- The parity of the four signed coefficients rules out the exceptional
double-norm case: the rational character codegree cannot be four modulo eight. -/
theorem integer_character_codegree_mod_eight (x y : ℤ) : (1+x^2+y^2)%8 ≠ 4 := by
  have sq (z : ℤ) : z^2%8 = 0 ∨ z^2%8 = 1 ∨ z^2%8 = 4 := by
    have h := Int.emod_nonneg z (by decide : (8:ℤ) ≠ 0)
    have k := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 8)
    simp only [pow_two,Int.mul_emod z z]
    interval_cases z%8 <;> decide
  rcases sq x with a | a | a <;> rcases sq y with b | b | b <;> omega

/-- For the two quadratic factors write the rational codegrees as γ and γ',
the corresponding traces as a and a', and the norms as b and b'. Integer
divisibility, the signed coefficient parity, and strict trace decrease exclude
all unequal norm ratios. -/
theorem quadratic_norm_eq_of_impure {g g' a a' b b' w v x y : ℤ}
    (hg : 2 ≤ g) (hg' : 2 ≤ g') (hv : 0 < v) (hw : 0 < w)
    (ra : a = v*(g-1)) (rb : b = v*g) (rn : b' = w*b)
    (rs : a'*g' = b'*(g'-1)) (div : g^2 ∣ b')
    (dec : a'+g' < a+g) (_pos : 4*b < a^2)
    (par : (a+g) % 4 = (a'+g') % 4) (sq : g = 1+x^2+y^2) : w = 1 := by
  have bp : 0 < b := rb ▸ mul_pos hv (by omega)
  have bp' : 0 < b' := rn ▸ mul_pos hw bp
  have ha' : 0 < a' := by
    have h : 0 < a'*g' := rs ▸ mul_pos bp' (by omega)
    exact pos_of_mul_pos_left h (by omega)
  have twice : b' ≤ 2*a' := by
    by_contra! h
    nlinarith only [rs,mul_pos (sub_pos.mpr h) (by omega : 0 < g'),
      mul_nonneg bp'.le (by omega : 0 ≤ g'-2)]
  have mulBound : w < 4 := by
    by_contra! h
    have bbig := mul_le_mul_of_nonneg_right h bp.le
    have gv := mul_nonneg (by omega : 0 ≤ v-1) (by omega : 0 ≤ g)
    nlinarith only [bbig,twice,rn,ra,rb,dec,gv,hg',hv]
  have dvd : g ∣ w*v := by
    obtain ⟨d,hd⟩ := div
    refine ⟨d,?_⟩
    apply mul_right_cancel₀ (show g ≠ 0 by omega)
    calc
      (w*v)*g = b' := by rw [rn,rb]; ring
      _ = (g*d)*g := hd.trans (by ring)
  have lower : g ≤ w*v := Int.le_of_dvd (mul_pos hw hv) dvd
  interval_cases w
  · rfl
  · have vg : v < g := by nlinarith only [ra,rb,rn,twice,dec,hg']
    obtain ⟨d,hd⟩ := dvd
    have d1 : d = 1 := by
      have p : 0 < d := pos_of_mul_pos_right (by rw [←hd]; omega) (by omega : 0 ≤ g)
      by_contra! bad
      have bd := mul_le_mul_of_nonneg_left (show 2 ≤ d by omega) (show 0 ≤ g by omega)
      omega
    have gv : g = 2*v := by rw [d1,mul_one] at hd; omega
    have eq : g' = 2 := by
      by_contra! bad
      have bound : 2*b' ≤ 3*a' := by
        by_contra! bigger
        nlinarith only [rs,mul_pos (sub_pos.mpr bigger) (by omega : 0 < g'),
          mul_nonneg bp'.le (by omega : 0 ≤ g'-3)]
      rw [gv] at ra rb dec
      nlinarith only [bound,hg',dec,ra,rb,rn,sq_nonneg (v-1)]
    rw [eq] at rs par
    have ar : a' = 2*v^2 := by rw [gv] at rb; nlinarith only [rs,rn,rb]
    have pp : (v*(2*v-1)+2*v)%4=(2*v^2+2)%4 := by simpa [ra,gv,ar] using par
    have pd : 4 ∣ v-2 := by
      have m : v*(2*v-1)+2*v ≡ 2*v^2+2 [ZMOD 4] := pp
      have h := Int.modEq_iff_dvd.mp m
      obtain ⟨q,hq⟩ := h
      exact ⟨-q,by nlinarith only [hq]⟩
    have mod : g % 8 = 4 := by obtain ⟨d,hd⟩ := pd; omega
    exact False.elim (integer_character_codegree_mod_eight x y (sq ▸ mod))
  · have v1 : v = 1 := by
      by_contra! bad
      have diff := mul_nonneg (show 0 ≤ v-2 by omega) (show 0 ≤ g by omega)
      nlinarith only [ra,rb,rn,twice,dec,hg',diff,hv]
    rw [v1] at lower ra rb
    norm_num at lower ra rb
    interval_cases g <;> norm_num at ra rb _pos <;> omega

/-- An impure table with equal unsigned and signed norms would place two
distinct positive global dimensions too close together. The two traces are
traces of algebraic integer quotients supplied by the central projectors. -/
theorem equal_norm_impurity_impossible {x x' y y' g h : ℝ}
    (px : 0 < x') (py : 0 < y') (xx : x' < x) (yy : y' < y)
    (hg : 2 ≤ g) (hh : 2 ≤ h) (norm : x*x'=y*y')
    (gx : (x+x')*g = (x*x')*(g-1)) (gy : (y+y')*h = (y*y')*(h-1))
    (decr : y+y'+h < x+x'+g)
    (T S : ℤ) (ht : (T:ℝ) = x/y+x'/y') (hs : (S:ℝ) = y/y'+y'/y) : False := by
  have X : 0 < x := px.trans xx
  have Y : 0 < y := py.trans yy
  have H : 0 < h := by linarith
  have G : 0 < g := by linarith
  let a := x+x'
  let b := y+y'
  let B := x*x'
  have pB : 0 < B := mul_pos X px
  have ex : a = B-B/g := by
    dsimp only [a,B]
    field_simp
    linarith only [gx]
  have ey : b = B-B/h := by
    dsimp only [b,B]
    rw [←norm] at gy
    field_simp
    linarith only [gy]
  have less : h < g := by
    by_contra! hl
    have al : a ≤ b := by rw [ex,ey]; linarith only [div_le_div_of_nonneg_left pB.le G hl]
    change b+h < a+g at decr
    linarith
  have ab : b < a := by rw [ex,ey]; linarith only [div_lt_div_of_pos_left pB H less]
  have dom : y < x := by
    by_contra! hl
    have comp : x' ≤ y := xx.le.trans hl
    have gap := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr comp) (sub_nonpos.mpr hl)
    dsimp only [a,b] at ab
    nlinarith only [gap,norm,mul_pos (sub_pos.mpr ab) Y]
  let t := x/y
  let s := y/y'
  have T1 : 1 < t := (one_lt_div Y).mpr dom
  have S1 : 1 < s := (one_lt_div py).mpr yy
  have eqT : (T:ℝ) = t+t⁻¹ := by
    rw [ht]
    change x/y+x'/y'=x/y+(x/y)⁻¹
    rw [inv_div]
    congr 1
    exact (div_eq_div_iff py.ne' X.ne').mpr (by linarith only [norm])
  have bound := quadratic_unit_separation T1 S1 T S eqT (by simpa [s] using hs)
  have major : 2*b ≤ a := by
    have prod : t*s*y' = x := by dsimp [t,s]; field_simp
    have inv : t⁻¹*y' = x' := by
      change (x/y)⁻¹*y'=x'
      rw [inv_div]
      field_simp
      linarith only [norm]
    have left : (s+1)*y' = y+y' := by dsimp [s]; field_simp
    have aux := mul_le_mul_of_nonneg_right bound py.le
    rw [mul_assoc,left,add_mul,prod,inv] at aux
    exact aux
  have unsigned : a < B := by rw [ex]; linarith only [div_pos pB G]
  have signed : B ≤ 2*b := by
    rw [ey]
    have half := div_le_div_of_nonneg_left pB.le (show (0:ℝ)<2 by norm_num) hh
    linarith
  linarith

end CatLib.RankThree
