/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.RankSix.Verification
public import CatLib.FusionRing.Table.Spectral
public import Mathlib.NumberTheory.Zsqrtd.ToReal

/-! # Rank 6

Model-table results from <https://hexagonmath.org/2611.01078v2>.
The quantifier over `Model` ranges over the published registry.
-/

@[expose] public section

namespace CatLib.RankSix

/-- Exact simple dimensions of the extremal model, stored in the quadratic integer ring. -/
def extremalCoordinates (i : Fin 6) : ℤ√5 :=
  (#v[⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨20, 9⟩] : Vector (ℤ√5) 6)[i]

noncomputable def extremalDimension (i : Fin 6) : ℝ :=
  Zsqrtd.toReal (d := 5) (by decide) (extremalCoordinates i)

theorem extremal_character : (table .nearGroupC5).DimensionCharacter extremalDimension := by
  constructor
  · intro i
    fin_cases i <;> norm_num [extremalDimension, extremalCoordinates, Zsqrtd.toReal_apply]
    positivity
  · have h : ∀ i j, extremalCoordinates i * extremalCoordinates j =
        ∑ k, ((table .nearGroupC5 i j k : ℕ) : ℤ√5) * extremalCoordinates k := by
      decide
    intro i j
    simpa only [extremalDimension, map_mul, map_sum, map_natCast] using
      congrArg (Zsqrtd.toReal (d := 5) (by decide)) (h i j)

theorem extremal_global_dimension :
    ∑ i, extremalDimension i ^ 2 = 810 + 360 * Real.sqrt 5 := by
  have h : ∑ i, extremalCoordinates i ^ 2 = (⟨810, 360⟩ : ℤ√5) := by decide
  have mapped := congrArg (Zsqrtd.toReal (d := 5) (by decide)) h
  rw [map_sum] at mapped
  simp only [map_pow] at mapped
  simpa only [extremalDimension, Zsqrtd.toReal_apply, Int.cast_ofNat] using mapped

/-- The uniform weight suffices to separate every other model from C₅+40. -/
def rowWeight (_ : Model) (_ : Fin 6) : ℕ := 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- On the published registry the sum of squared spectral radii has a sharp upper bound
and a unique maximizer. -/
theorem sharp_global_dimension (m : Model) :
    (table m).globalFPDim ≤ 810 + 360 * Real.sqrt 5 ∧
    ((table m).globalFPDim = 810 + 360 * Real.sqrt 5 ↔ m = .nearGroupC5) := by
  by_cases he : m = .nearGroupC5
  · subst m
    have eq : (table .nearGroupC5).globalFPDim = ∑ i, extremalDimension i ^ 2 :=
      extremal_character.globalFPDim_eq
    simp [eq, extremal_global_dimension]
  · let b (a : Model) := (table a).rowBound (rowWeight a)
    have cert : ∀ a : Model, a ≠ .nearGroupC5 →
        (∀ k, 0 < rowWeight a k) ∧
        (∑ i, b a i ^ 2) ≤ 1284 := by
      dsimp only [b]
      decide +kernel
    obtain ⟨hw, hsum⟩ := cert m he
    have bound := (table m).globalFPDim_le_sum_rowBound_sq (rowWeight m) hw
    have h' : (table m).globalFPDim ≤ 1284 := bound.trans (by exact_mod_cast hsum)
    have hs := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
    have sep : (1284 : ℝ) < 810 + 360 * Real.sqrt 5 := by
      nlinarith [Real.sqrt_nonneg (5 : ℝ)]
    have hstrict := lt_of_le_of_lt h' sep
    exact ⟨hstrict.le, iff_of_false hstrict.ne he⟩

end CatLib.RankSix
