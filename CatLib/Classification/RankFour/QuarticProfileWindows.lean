/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticProfileGram

/-! # Certified rational comparisons of the four quartic weights

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.QuarticProfiles
open CatLib.RankFour.QuarticDescent
local notation "derivQ" => CatLib.RankFour.QuarticDescent.deriv

structure Window where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def Window.Contains (I : Window) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def term (I : Window) (c : ℚ) (n : ℕ) : Window :=
  if 0≤c then ⟨c*I.lo^n,c*I.hi^n⟩ else ⟨c*I.hi^n,c*I.lo^n⟩

private theorem contains_term {I : Window} (nonneg : 0≤I.lo) {x : ℝ} (inside : I.Contains x) (c : ℚ) (n : ℕ) :
    (term I c n).Contains ((c:ℝ)*x^n) := by
  have lo : (I.lo:ℝ)^n ≤ x^n := pow_le_pow_left₀ (by exact_mod_cast nonneg) inside.1 n
  have hi : x^n ≤ (I.hi:ℝ)^n := pow_le_pow_left₀ (by linarith [inside.1,(show (0:ℝ)≤I.lo by exact_mod_cast nonneg)]) inside.2 n
  by_cases sign : 0≤c
  · have pos : (0:ℝ)≤c := by exact_mod_cast sign
    simpa [term,sign,Window.Contains] using And.intro (mul_le_mul_of_nonneg_left lo pos) (mul_le_mul_of_nonneg_left hi pos)
  · have neg : (c:ℝ)≤0 := by exact_mod_cast (le_of_not_ge sign)
    simpa [term,sign,Window.Contains] using And.intro (mul_le_mul_of_nonpos_left hi neg) (mul_le_mul_of_nonpos_left lo neg)

def enclose (I : Window) (a b c d : ℚ) : Window :=
  let u := term I a 3
  let v := term I b 2
  let w := term I c 1
  ⟨u.lo+v.lo+w.lo+d,u.hi+v.hi+w.hi+d⟩

private theorem contains_cubic {I : Window} (nonneg : 0≤I.lo) {x : ℝ} (inside : I.Contains x) (a b c d : ℚ) :
    (enclose I a b c d).Contains (((a*x+b)*x+c)*x+d) := by
  obtain ⟨l₁,h₁⟩ := contains_term nonneg inside a 3
  obtain ⟨l₂,h₂⟩ := contains_term nonneg inside b 2
  obtain ⟨l₃,h₃⟩ := contains_term nonneg inside c 1
  unfold Window.Contains enclose
  push_cast
  exact ⟨by linarith only [l₁,l₂,l₃],by linarith only [h₁,h₂,h₃]⟩

/-- A rational enclosure of a nonnegative weight W(x)/P'(x) on I. When
the derivative straddles zero the probability bound [0,1] is retained. -/
def weightWindow (P : RatioPolynomial) (m₂ m₃ : ℤ) (I : Window) : Window :=
  let W := enclose I 1 (1-P.t) (P.s-P.t+m₂) (m₃-P.t*m₂+P.s-P.k)
  let D := enclose I 4 (-3*P.t) (2*P.s) (-P.k)
  if D.lo>0 then ⟨W.lo/D.hi,W.hi/D.lo⟩
  else if D.hi<0 then ⟨W.hi/D.lo,W.lo/D.hi⟩
  else ⟨0,1⟩

private theorem weight_inside (P : RatioPolynomial) (m₂ m₃ : ℤ) (I : Window)
    (nonneg : 0≤I.lo) (x q : ℝ) (inside : I.Contains x) (positive : 0≤q) (unit : q≤1)
    (weight : q*derivQ P x=numerator P (m₂:ℝ) m₃ x) :
    (weightWindow P m₂ m₃ I).Contains q := by
  let W := enclose I 1 (1-P.t) (P.s-P.t+m₂) (m₃-P.t*m₂+P.s-P.k)
  let D := enclose I 4 (-3*P.t) (2*P.s) (-P.k)
  have w : W.Contains (q*derivQ P x) := by
    rw [weight]
    simpa [W,numerator] using contains_cubic nonneg inside 1 (1-P.t) (P.s-P.t+m₂) (m₃-P.t*m₂+P.s-P.k)
  have d : D.Contains (derivQ P x) := by
    convert contains_cubic nonneg inside 4 (-3*P.t) (2*P.s) (-P.k) using 2; push_cast; dsimp [CatLib.RankFour.QuarticDescent.deriv]; ring
  have min := mul_le_mul_of_nonneg_left d.1 positive
  have max := mul_le_mul_of_nonneg_left d.2 positive
  change (if D.lo>0 then _ else if D.hi<0 then _ else _ : Window).Contains q
  split_ifs with pos neg
  · have hl : (0:ℝ)<D.lo := by exact_mod_cast pos
    have hh := hl.trans_le (d.1.trans d.2)
    simp only [Window.Contains,Rat.cast_div]
    exact ⟨(div_le_iff₀ hh).mpr (w.1.trans max),(le_div_iff₀ hl).mpr (min.trans w.2)⟩
  · have hh : (D.hi:ℝ)<0 := by exact_mod_cast neg
    have hl := (d.1.trans d.2).trans_lt hh
    simp only [Window.Contains,Rat.cast_div]
    exact ⟨(div_le_iff_of_neg hl).mpr (min.trans w.2),(le_div_iff_of_neg hh).mpr (w.1.trans max)⟩
  · simpa [Window.Contains] using And.intro positive unit

/-- A change of sign guarantees that the window contains an actual root. -/
def crosses (P : RatioPolynomial) (I : Window) : Bool :=
  decide (0≤I.lo ∧ I.lo≤I.hi ∧ poly P I.lo*poly P I.hi<0)

private theorem contains_root (P : RatioPolynomial) (x : Fin 4 → ℝ) (r : P.roots (x 0) (x 1) (x 2) (x 3))
    (I : Window) (h : crosses P I=true) : ∃ i,I.Contains (x i) := by
  obtain ⟨_,order,sign⟩ := of_decide_eq_true h
  by_contra! none
  have same (i) : 0≤((I.lo:ℝ)-x i)*((I.hi:ℝ)-x i) := by
    have impossible := none i
    unfold Window.Contains at impossible
    have ord : (I.lo:ℝ)≤I.hi := by exact_mod_cast order
    by_cases lo : (I.lo:ℝ)≤x i
    · have hi : (I.hi:ℝ)<x i := lt_of_not_ge (fun h => impossible ⟨lo,h⟩)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  have bad : poly P (I.lo:ℝ)*poly P (I.hi:ℝ)<0 := by
    unfold poly at sign ⊢; exact_mod_cast sign
  rw [poly_roots P x r,poly_roots P x r] at bad
  nlinarith only [mul_nonneg (mul_nonneg (same 0) (same 1)) (mul_nonneg (same 2) (same 3)),bad]

/-- At the upper endpoint of a window isolating the first root, the three
nonconstant Taylor coefficients of P(u-z) have positive signs. -/
def firstWindow (P : RatioPolynomial) (I : Window) : Bool :=
  let u := I.hi
  decide (derivQ P u<0 ∧ 0≤6*u^2-3*P.t*u+P.s ∧ 0≤(P.t:ℚ)-4*u)

private theorem first_root (P : RatioPolynomial) (x : Fin 4 → ℝ) (r : P.roots (x 0) (x 1) (x 2) (x 3))
    (least : ∀ i,x 0≤x i) (I : Window) (h : crosses P I=true) (first : firstWindow P I=true) :
    I.Contains (x 0) := by
  obtain ⟨i,hi⟩ := contains_root P x r I h
  by_contra ne
  have strict := lt_of_le_of_ne (least i) (fun eq => ne (eq ▸ hi))
  let u : ℝ := I.hi
  let a := u-x i
  let b := u-x 0
  have ap : 0≤a := sub_nonneg.mpr hi.2
  have ab : a<b := by dsimp [a,b]; linarith
  obtain ⟨hd,h₂,h₃⟩ := of_decide_eq_true first
  have d : derivQ P u<0 := by unfold CatLib.RankFour.QuarticDescent.deriv at hd ⊢; dsimp [u]; exact_mod_cast hd
  have c : (0:ℝ)≤6*u^2-3*P.t*u+P.s := by dsimp [u]; exact_mod_cast h₂
  have t : (0:ℝ)≤P.t-4*u := by dsimp [u]; exact_mod_cast h₃
  have roots (j : Fin 4) : poly P (x j)=0 := by
    rw [poly_roots P x r]
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> simp
  have exp (z : ℝ) : poly P (u-z)=poly P u-derivQ P u*z+(6*u^2-3*P.t*u+P.s)*z^2+
      (P.t-4*u)*z^3+z^4 := by simp only [poly,CatLib.RankFour.QuarticDescent.deriv]; ring
  have diff : poly P (u-a)<poly P (u-b) := by
    rw [exp,exp]
    linarith only [mul_lt_mul_of_pos_left ab (neg_pos.mpr d),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap ab.le 2) c,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap ab.le 3) t,pow_le_pow_left₀ ap ab.le 4]
  rw [show u-a=x i by dsimp [a];ring,show u-b=x 0 by dsimp [b];ring,roots,roots] at diff
  exact (lt_irrefl _ diff)

/-- An arbitrary list of rational windows can certify impossible weights.
All decisions use exact rational arithmetic. -/
def compatible (P : RatioPolynomial) (m₂ m₃ : ℤ) (windows : List Window) : Bool :=
  let checked := windows.filter (crosses P)
  checked.all fun I =>
    let w := weightWindow P m₂ m₃ I
    decide (0<w.hi) && (!firstWindow P I || checked.all fun J => decide (w.lo≤(weightWindow P m₂ m₃ J).hi))

theorem compatible_of_roots (P : RatioPolynomial) (m₂ m₃ : ℤ) (x q : Fin 4 → ℝ)
    (r : P.roots (x 0) (x 1) (x 2) (x 3)) (least : ∀ i,x 0≤x i)
    (qleast : ∀ i,q 0≤q i) (qpos : ∀ i,0<q i) (mass : ∑ i,q i=1)
    (first : ∑ i,q i*x i=1) (sec : ∑ i,q i*x i^2=(m₂:ℝ)) (third : ∑ i,q i*x i^3=(m₃:ℝ))
    (windows : List Window) : compatible P m₂ m₃ windows=true := by
  have inside (I : Window) (h : crosses P I=true) (i : Fin 4) (w : I.Contains (x i)) :
      (weightWindow P m₂ m₃ I).Contains (q i) := by
    refine weight_inside P m₂ m₃ I (of_decide_eq_true h).1 _ _ w (qpos i).le ?_
      (recover_weight P x q r mass first _ _ sec third i)
    rw [←mass]
    exact Finset.single_le_sum (fun j _ => (qpos j).le) (Finset.mem_univ i)
  apply List.all_eq_true.mpr
  intro I hI
  have cI := (List.mem_filter.mp hI).2
  obtain ⟨i,hi⟩ := contains_root P x r I cI
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (by exact_mod_cast (qpos i).trans_le (inside I cI i hi).2),?_⟩
  by_cases firstI : firstWindow P I=true
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro J hJ
    have cJ := (List.mem_filter.mp hJ).2
    obtain ⟨j,hj⟩ := contains_root P x r J cJ
    apply decide_eq_true
    exact_mod_cast (inside I cI 0 (first_root P x r least I cI firstI)).1.trans ((qleast j).trans (inside J cJ j hj).2)
  · simp [firstI]

end CatLib.RankFour.QuarticProfiles
