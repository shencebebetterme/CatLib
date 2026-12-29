/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:35:00 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.Arithmetic
public import CatLib.Modular.RadicalPair

/-! # Numerical constraints on the two near-group moments

The square root is allowed to have either sign, so the result applies
to any spherical pivot, including its Galois conjugates.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.FourInvertibles
open CongruenceProjection QuadraticCharacter
open scoped MatrixGroups InnerProductSpace
set_option maxHeartbeats 650000

theorem discriminant {a : ℕ} (ha : 0 < a) :
    ∃ (d : ℕ) (s : ℤ), Squarefree d ∧ 1 < d ∧
      16 * ((a:ℤ)^2 + 1) = d*s^2 ∧
      (a = 3 → 40 ≤ fundamentalDiscriminant d) ∧
      (a = 4 → 17 ≤ fundamentalDiscriminant d) := by
  by_cases h₃ : a = 3
  · subst a
    exact ⟨10,4,by decide +kernel,by decide,by norm_num,by decide,by decide⟩
  by_cases h₄ : a = 4
  · subst a
    exact ⟨17,4,by decide +kernel,by decide,by norm_num,by decide,by decide⟩
  obtain ⟨d,b,dp,_,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (by positivity : 0 < a^2+1)
  have ne : d ≠ 1 := by
    intro e
    rw [e,mul_one] at eq
    rcases le_or_gt b a with h|h
    · nlinarith
    have : a+1 ≤ b := h
    nlinarith
  refine ⟨d,4*b,sf,by omega,?_,by omega,by omega⟩
  have e : (b:ℤ)^2*d = (a:ℤ)^2+1 := by exact_mod_cast eq
  rw [← e]
  ring

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V)} {v w : V}
local notation "A" => ρ (inversion (ZMod N))
local notation "B" => ρ (upper 2)
set_option quotPrecheck false
local notation "x" => (inner ℂ v (A v)).re
local notation "y" => (inner ℂ (B (A v)) (A v)).re
variable (hv : UpperType ρ χ 1 v) (quad : χ.IsQuadratic) (even : χ.Even)
    (ne : 1 < χ.conductor) (nv : ‖v‖^2 = 2)
include hv quad even ne nv

theorem constrain {a : ℕ} {b R : ℝ} (ha : 0 < a) (hb : 2 ≤ b)
    (sq : R^2 = 16*((a:ℝ)^2+1))
    (first : R*x = -2*a) (second : 2*(a:ℝ)*b-4 ≤ -R*y)
    (three : a = 3 → 40 ≤ χ.conductor) (four : a = 4 → 17 ≤ χ.conductor) :
    a = 1 ∨ a = 2 ∧ b < 4 := by
  obtain ⟨small,_,odd,ev,five⟩ := hv.joint_normalized quad even ne (by norm_num) nv
  rcases lt_trichotomy 0 R with h|h|h
  · exact parameter_bound (t := R/4) ha hb (by positivity) (by linarith)
      (by linarith) (by linarith) small odd ev five three four
  · nlinarith
  apply parameter_bound (t := -R/4) («x» := -(x/2)) («y» := -(y/2))
      ha hb (by linarith) (by linarith) (by linarith) (by linarith) small _ _ _ three four
  · simpa only [abs_neg] using odd
  · simpa only [abs_neg] using ev
  · simpa only [mul_neg,← neg_add,abs_neg] using five

theorem forbid (hw : UpperType ρ χ 1 w)
    (nw : ‖w‖^2 = 2) (orth : inner ℂ v w = 0)
    (vw : inner ℂ v (A w) = inner ℂ v (A v))
    (wv : inner ℂ w (A v) = inner ℂ v (A v))
    (ww : inner ℂ w (A w) = inner ℂ v (A v))
    (rot : inner ℂ (B (A w)) (A w) = inner ℂ (B (A v)) (A v))
    {R : ℝ} (sq : R^2 = 80) (first : R*x = -4) (second : 4 ≤ -R*y) : False := by
  have threshold : x^2 = 1/5 := by
    have t := congrArg (fun a : ℝ => a^2) first
    simp only [mul_pow,sq] at t
    linarith
  have h := hv.paired_bound hw quad even ne nv nw orth vw wv ww rot threshold
  have k := mul_le_mul_of_nonneg_left h (abs_nonneg R)
  have mag : |R| = 4 * Real.sqrt 5 := by
    have s : Real.sqrt 5 ^ 2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [sq_abs R,abs_nonneg R,Real.sqrt_nonneg (5:ℝ)]
  have aux : 4*Real.sqrt 5 * (2/Real.sqrt 5) = 8 := by
    have hx : Real.sqrt 5 ≠ 0 := by positivity
    field_simp
    norm_num
  rw [← abs_mul,mag,aux] at k
  linarith only [(abs_le.mp k).1,first,second]

end CatLib.RankFive.FourInvertibles
