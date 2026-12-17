/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:23:24 +08:00
-/
module

public import CatLib.Models.SlTwo.Category
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! # The semion modular category at level one

The nontrivial line `s` satisfies `s ⊗ s ≅ 𝟙`, with `Fˢₛₛₛ = -1` and
`R⁰ₛₛ = i`. The finite coherence checks are equalities in the Gaussian
integers, transported to `ℂ` by the ring homomorphism `GaussianInt.toComplex`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.SlTwo.LevelOne

/-- The semion has twist `θ(1) = i`. -/
theorem twist_one : twist 1 1 = Complex.I := by
  rw [twist_def, ← Complex.exp_pi_div_two_mul_I]
  congr 1
  norm_num
  ring

theorem qdim_one : qdim 1 1 = 1 := by
  rw [qdim_def, sMatrix_symm, show (1 : Weight 1) = (0 : Weight 1).rev by decide,
    sMatrix_reflect]
  simp

/-- The vacuum exchange of two semions is `i`, so their monodromy is `-1`. -/
theorem crossing_one : crossing 1 1 1 0 = Complex.I := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [Complex.I_mul_I, ← twist_one, twist_mul_crossing_vacuum]
  simp

/-- The nontrivial normalized `ℤ/2`-cocycle `(-1)^(abc)`, zero off the fusion trees. -/
def symbol (a b c d x y : Weight 1) : GaussianInt :=
  if (channels 1).allows a b x && (channels 1).allows x c d &&
     (channels 1).allows b c y && (channels 1).allows a y d then
    if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1
  else 0

private def phase (a b c : Weight 1) : GaussianInt :=
  if (channels 1).allows a b c then
    if a = 1 ∧ b = 1 then ⟨0, 1⟩ else 1
  else 0

private theorem phase_eq (a b c : Weight 1) :
    GaussianInt.toComplex (phase a b c) = crossing 1 a b c := by
  by_cases h : (channels 1).allows a b c
  · rw [phase, ite_eq_left h]
    have valid : (a = 0 ∧ c = b) ∨ (b = 0 ∧ c = a) ∨ (a = 1 ∧ b = 1 ∧ c = 0) := by
      revert h
      decide +revert
    rcases valid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp
    · rw [crossing_comm]
      simp
    · rw [crossing_one, ite_eq_left ⟨rfl, rfl⟩]
      change ((⟨0, 1⟩ : GaussianInt) : ℂ) = _
      simp [GaussianInt.toComplex_def]
  · simp [phase, h, crossing_zero 1 a b c h]

private theorem row_identity (a b c d x y : Weight 1) :
    ∑ z, symbol a b c d x z * symbol a b c d y z =
      if x = y ∧ ((channels 1).allows a b x && (channels 1).allows x c d) then 1 else 0 := by
  rw [Fin.sum_univ_two]
  decide +revert

private theorem pentagon_identity (a b c d e x p z t : Weight 1) :
    ∑ y, symbol a b c p x y * symbol a y d e p t * symbol b c d t y z =
      symbol x c d e p z * symbol a b z e x t := by
  rw [Fin.sum_univ_two]
  decide +revert

private theorem hexagon_identity (a b c d i j : Weight 1) :
    ∑ l, symbol a b c d i l * phase a l d * symbol b c a d l j =
      phase a b i * symbol b a c d i j * phase a c j := by
  rw [Fin.sum_univ_two]
  decide +revert

/-- The two-label recoupling system, with both the pentagon and the hexagon verified. -/
def data : RecouplingData 1 where
  F a b c d x y := GaussianInt.toComplex (symbol a b c d x y)
  supported a b c d x y := by
    contrapose!
    intro h
    simp [symbol, h]
  reflection a b c d x y := congrArg GaussianInt.toComplex
    (show symbol a b c d x y = symbol c b a d y x by decide +revert)
  rows a b c d x y := by
    simpa only [map_sum, map_mul, apply_ite GaussianInt.toComplex, map_one, map_zero]
      using congrArg GaussianInt.toComplex (row_identity a b c d x y)
  triangle a b d h := by
    have hs : symbol a 0 b d a b = 1 := by revert h; decide +revert
    rw [hs, map_one]
  pentagon a b c d e x p z t := by
    simpa only [map_sum, map_mul] using
      congrArg GaussianInt.toComplex (pentagon_identity a b c d e x p z t)
  hexagon a b c d i j := by
    simpa only [map_sum, map_mul, phase_eq] using
      congrArg GaussianInt.toComplex (hexagon_identity a b c d i j)
  vacuum a := by
    rcases (show a = 0 ∨ a = 1 by decide +revert) with rfl | rfl
    · rw [show symbol 0 0 0 0 0 0 = 1 by decide]
      simp
    · rw [show symbol 1 1 1 1 0 0 = -1 by decide, qdim_one]
      simp

/-- The level-one modular tensor category `SU(2)₁`. -/
abbrev Category := data.Category

/-- The only nonzero change-of-basis entries are the real signs `±1`. -/
theorem data_real (a b c d x y : Weight 1) :
    star (data.F a b c d x y) = data.F a b c d x y := by
  simp only [data, symbol]
  split_ifs <;> simp

/-- The nontrivial simple object `s` at level one. -/
abbrev semion : Category := data.line 1

/-- The tensor square of the semion is the tensor unit. -/
def semionSquare : semion ⊗ semion ≅ 𝟙_ Category :=
  (channels 1).lineTensorIsoOfUnique (k := ℂ) 1 1 0 (by decide)

/-- The twist on the nontrivial simple object is `i · id`. -/
theorem twist_semion : data.ribbon.θ.hom.app semion = Complex.I • 𝟙 semion := by
  rw [← twist_one]
  exact data.twist_line 1

/-- Modularity of the semion category, with no recoupling assumptions. -/
theorem modular : data.ribbon.IsModular ℂ := data.modular

end CatLib.SlTwo.LevelOne
