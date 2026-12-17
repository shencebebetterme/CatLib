/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.Tactic

/-! # The Fibonacci fusion and braiding coefficients

The two simple labels are the tensor unit and `τ`, with `τ ⊗ τ ≅ 𝟙 ⊞ τ`.
We use the real symmetric gauge for the associator and the chirality with
braiding phases `exp(-4πi/5)` and `exp(3πi/5)`. See Trebst, Troyer, Wang
and Ludwig, *A short introduction to Fibonacci anyon models*, §2.
-/

@[expose] public section

noncomputable section

namespace CatLib.Fibonacci

/-- The simple labels of the Fibonacci fusion rules. -/
inductive Label
  | vacuum
  | tau
  deriving DecidableEq, Repr

open Label

instance : Fintype Label where
  elems := {vacuum, tau}
  complete i := by cases i <;> simp

/-- A pair of labels fuses to the indicated output with multiplicity one. -/
def allowed : Label → Label → Label → Bool
  | vacuum, b, c => b == c
  | tau, vacuum, c => tau == c
  | tau, tau, _ => true

/-- The inverse of the positive golden ratio, viewed as a complex scalar. -/
def u : ℂ := (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ)

/-- The off-diagonal coefficient of the unitary Fibonacci associator. -/
def s : ℂ := ((Real.sqrt ((Real.sqrt 5 - 1) / 2) : ℝ) : ℂ)

/-- The upper-half-plane root of `q² + u q + 1 = 0`, i.e. the phase `exp(3πi/5)`. -/
def q : ℂ := (-u + Complex.I * (Real.sqrt (4 - ((Real.sqrt 5 - 1) / 2) ^ 2) : ℂ)) / 2

theorem u_sq : u ^ 2 = 1 - u := by
  unfold u
  norm_cast
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]

theorem s_sq : s ^ 2 = u := by
  unfold s u
  norm_cast
  rw [Real.sq_sqrt]
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ)), Real.sqrt_nonneg 5]

theorem q_sq : q ^ 2 = -u * q - 1 := by
  let v : ℝ := (Real.sqrt 5 - 1) / 2
  have bounds : 0 ≤ 4 - v ^ 2 := by
    dsimp [v]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ)), Real.sqrt_nonneg 5]
  have h : (Real.sqrt (4 - v ^ 2) : ℂ) ^ 2 = 4 - (v : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt bounds
  change ((-(v : ℂ) + Complex.I * (Real.sqrt (4 - v ^ 2) : ℂ)) / 2) ^ 2 =
    -(v : ℂ) * ((-(v : ℂ) + Complex.I * (Real.sqrt (4 - v ^ 2) : ℂ)) / 2) - 1
  linear_combination (Real.sqrt (4 - v ^ 2) : ℂ) ^ 2 / 4 * Complex.I_sq - h / 4

/-- The exchange phase is a unit because its quadratic equation has constant term one. -/
theorem q_ne_zero : q ≠ 0 := by
  intro h
  simpa [h] using q_sq

/-- Fusion coefficients of the associator `(a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)`.
The channel `e` belongs to the left bracketing and `f` to the right bracketing. -/
def F (a b c d e f : Label) : ℂ :=
  if allowed a b e && allowed e c d && allowed b c f && allowed a f d then
    match a, b, c, d, e, f with
    | tau, tau, tau, tau, vacuum, vacuum => u
    | tau, tau, tau, tau, tau, tau => -u
    | tau, tau, tau, tau, _, _ => s
    | _, _, _, _, _, _ => 1
  else 0

/-- Braiding in a simple channel. Between two copies of `τ` the vacuum
channel has phase `z²` and the `τ` channel has phase `z`. -/
def braiding (z : ℂ) (a b c : Label) : ℂ :=
  if allowed a b c then
    match a, b, c with
    | tau, tau, vacuum => z ^ 2
    | tau, tau, tau => z
    | _, _, _ => 1
  else 0

/-- The Fibonacci braiding in the chosen chirality. -/
def R : Label → Label → Label → ℂ := braiding q

/-- A sum over Fibonacci labels is the sum of its vacuum and `τ` terms. -/
theorem sum_labels {A : Type*} [AddCommMonoid A] (f : Label → A) :
    ∑ i, f i = f vacuum + f tau := by
  have allLabels : (Finset.univ : Finset Label) = {vacuum, tau} := rfl
  simp [allLabels]

end CatLib.Fibonacci
