/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:53:12 +08:00
-/
module

public import CatLib.Classification.RankFour.Associativity
public import CatLib.Classification.RankFour.DualPairCodegreeBounds
public import Mathlib.Analysis.Complex.Trigonometric

/-! # The pair of nonreal characters in the rank-four dual-pair presentation

In the basis (1,Y,X,Z), multiplication by Y and by X+Z on the difference
X−Z gives the integers c−d and e−f. The two values on X and Z differ
by the square root of the negative repeated codegree.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour

/-- Scalar extension commutes with the six-parameter multiplication table. -/
theorem dualPairTable_intCast {F : Type*} [Ring F] (a b c d e f : ℤ) (i j k : Fin 4) :
    ((dualPairTable a b c d e f i j k : ℤ) : F) = dualPairTable (a:F) b c d e f i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [dualPairTable,Matrix.cons_val]

/-- The common formal codegree of the two nonreal characters in equation (4.1). -/
def pairCodegree (c d e f : ℤ) : ℤ := 2 + (e-f)^2 + 2*(c-d)^2

/-- The trace and the value at the self-dual nonunit have opposite parity. -/
theorem pairCodegree_parity {a b c d e f : ℤ} (h : DualPairEquations a b c d e f) :
    (e-f)%2 ≠ (c-d)%2 := by
  obtain ⟨_,_,_,eq⟩ := h
  have sq (x : ℤ) : x^2%2 = x%2 := by
    rw [sq, Int.mul_emod]
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h|h <;> simp [h]
  have hc := sq c
  have hd := sq d
  have he := sq e
  have hf := sq f
  omega

/-- Character equation for all 16 basis products, with either square root. -/
theorem nonreal_character {a b c d e f : ℤ} (h : DualPairEquations a b c d e f)
    (r : ℂ) (hr : r^2 = -(pairCodegree c d e f : ℂ)) :
    let χ : Fin 4 → ℂ := ![1,c-d,((e:ℂ)-f+r)/2,((e:ℂ)-f-r)/2]
    ∀ i j, χ i * χ j = ∑ k, (dualPairTable a b c d e f i j k : ℂ) * χ k := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have eq₁ : (a:ℂ)*c-b^2+2*b*e-c^2-d^2+1=0 := by exact_mod_cast h₁
  have eq₂ : (a:ℂ)*d-b^2+b*e+b*f-2*c*d=0 := by exact_mod_cast h₂
  have eq₃ : (b:ℂ)*(c-d)+d*(e-f)=0 := by exact_mod_cast h₃
  have eq₄ : -(c:ℂ)^2+d^2-e^2+f^2-1=0 := by exact_mod_cast h₄
  simp only [pairCodegree, Int.cast_add, Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hr
  intro χ i j
  fin_cases i <;> fin_cases j <;> simp [χ, dualPairTable, Fin.sum_univ_four, Matrix.cons_val] <;>
    first | linear_combination -eq₁ + eq₂ | linear_combination -eq₃ |
      linear_combination eq₄/2 + hr/4 | linear_combination eq₄/2 - hr/4

/-- The two rows are complex conjugates. Their usual squared Hermitian norm
is the displayed integer codegree. -/
theorem nonreal_character_pair {a b c d e f : ℤ} (h : DualPairEquations a b c d e f) :
    ∃ x : ℂ, x ≠ star x ∧
      (let χ : Fin 4 → ℂ := ![1,c-d,x,star x]
       (∀ i j, χ i * χ j = ∑ k, (dualPairTable a b c d e f i j k : ℂ) * χ k) ∧
       (∑ i, χ i * star (χ i)) = (pairCodegree c d e f : ℂ)) := by
  let g := pairCodegree c d e f
  have hg : 0 < g := by dsimp [g,pairCodegree]; positivity
  let u := Real.sqrt (g : ℝ)
  have up : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hg)
  have us : u^2 = (g : ℝ) := Real.sq_sqrt (le_of_lt (by exact_mod_cast hg))
  let r := (u:ℂ)*Complex.I
  have sq : r^2 = -(g:ℂ) := by
    rw [show r^2 = (u:ℂ)^2*Complex.I^2 from mul_pow .., Complex.I_sq, ← Complex.ofReal_pow, us]
    push_cast; ring
  let A := (e:ℂ)-f
  let x := (A+r)/2
  have conj : star x = (A-r)/2 := by simp [x,A,r,sub_eq_add_neg]
  refine ⟨x, ?_, ?_⟩
  · intro eq
    rw [conj] at eq
    have rz : r = 0 := by dsimp [x] at eq; linear_combination eq
    have := sq
    rw [rz] at this
    norm_num at this
    omega
  · dsimp only
    constructor
    · rw [conj]
      exact nonreal_character h r sq
    · simp only [Fin.sum_univ_four, Matrix.cons_val, star_star, star_sub, star_intCast, star_one, one_mul]
      rw [conj]
      dsimp only [x,A]
      have sq' : r^2 = -(2+((e:ℂ)-f)^2+2*((c:ℂ)-d)^2) := by simpa [g,pairCodegree] using sq
      push_cast [pairCodegree]
      linear_combination -sq'/2

/-- A positive row with equal value on X and Z lies in the real factor.
For repeated codegree three or four, the sole free coefficient is the
noninvertible multiplicity in (4.3). This also applies to signed tables. -/
theorem dualPair_small_codegree {a b c d e f : ℤ} (h : DualPairEquations a b c d e f)
    (v w : ℝ) (hv : 0 < v) (hw : 0 < w)
    (row : ∀ i j : Fin 4, ![1,v,w,w] i * ![1,v,w,w] j =
      ∑ k, (dualPairTable a b c d e f i j k : ℝ) * ![1,v,w,w] k)
    (small : pairCodegree c d e f = 3 ∨ pairCodegree c d e f = 4) :
    (b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 1 ∧ w = 1 ∧ v^2 = 3+a*v) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ e = f ∧ v = 1 ∧ w^2 = 1+2*e*w) := by
  have yy := row 1 1
  have yx := row 1 2
  have xx := row 2 2
  have xz := row 2 3
  norm_num [dualPairTable, Fin.sum_univ_four, Matrix.cons_val] at yy yx xx xz
  have orth : 1+((c:ℝ)-d)*v+((e:ℝ)-f)*w=0 := by linear_combination xx-xz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have asq : (e-f)^2 ≤ 2 := by rcases small with g|g <;> dsimp [pairCodegree] at g <;> nlinarith [sq_nonneg (c-d)]
  have tsq : (c-d)^2 ≤ 1 := by rcases small with g|g <;> dsimp [pairCodegree] at g <;> nlinarith [sq_nonneg (e-f)]
  have interval {z : ℤ} (hz : z^2 ≤ 2) : z = -1 ∨ z = 0 ∨ z = 1 := by
    by_contra! contra
    rcases (show z ≤ -2 ∨ 2 ≤ z by omega) with lo|hi
    · nlinarith only [hz, mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) (show 2 ≤ -z by omega)]
    · nlinarith only [hz, mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) hi]
  have badA : ¬(e-f = 1 ∧ c-d = 0) := by
    rintro ⟨s,t⟩
    have S : (e:ℝ)-f = 1 := by exact_mod_cast s
    have T : (c:ℝ)-d = 0 := by exact_mod_cast t
    rw [S,T] at orth
    linarith
  have badT : ¬(e-f = 0 ∧ c-d = 1) := by
    rintro ⟨s,t⟩
    have S : (e:ℝ)-f = 0 := by exact_mod_cast s
    have T : (c:ℝ)-d = 1 := by exact_mod_cast t
    rw [S,T] at orth
    linarith
  have pair : (e-f = -1 ∧ c-d = 0) ∨ (e-f = 0 ∧ c-d = -1) := by
    rcases interval asq with s|s|s <;> rcases interval (z := c-d) (by omega) with t|t|t <;>
      simp_all [pairCodegree]
  rcases pair with ⟨s,t⟩|⟨s,t⟩
  · have cd : c = d := by omega
    have ef : f = e+1 := by omega
    subst c f
    have ez : e = 0 := by nlinarith only [h₄]
    subst e
    have dz : d = 0 := by nlinarith only [h₃]
    subst d
    norm_num at h₁ yy yx orth xx ⊢
    have W : w = 1 := by linarith only [orth]
    have B : (b:ℝ) = 1 := by apply mul_right_cancel₀ hv.ne'; nlinarith only [yx, congrArg (v*·) W]
    have bi : b = 1 := by exact_mod_cast B
    refine ⟨bi, W, ?_⟩
    rw [bi,W] at yy
    norm_num at yy
    nlinarith only [yy]
  · have ef : e = f := by omega
    have cd : c = d-1 := by omega
    subst e c
    have dz : d = 1 := by nlinarith only [h₄]
    subst d
    have bz : b = 0 := by nlinarith only [h₃]
    subst b
    norm_num at h₂ yy orth xx ⊢
    have V : v = 1 := by linarith only [orth]
    rw [V] at yy
    have A : (a:ℝ) = 0 := by linarith only [yy]
    have ai : a = 0 := by exact_mod_cast A
    exact ⟨ai,V,by rw [V] at xx; nlinarith only [xx]⟩

end CatLib.RankFour
