/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.RankFive.Verification
public import CatLib.FusionRing.Table.Spectral
public import Mathlib.NumberTheory.Zsqrtd.ToReal

/-! # Rank 5

Model-table results from <https://hexagonmath.org/2611.00986v2>.
The quantifier over `Model` ranges over the published registry.
-/

@[expose] public section

namespace CatLib.RankFive

/-- Exact simple dimensions of the extremal model, stored in the quadratic integer ring. -/
def extremalCoordinates (i : Fin 5) : ℤ√3 :=
  (#v[⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 2⟩, ⟨3, 2⟩] : Vector (ℤ√3) 5)[i]

noncomputable def extremalDimension (i : Fin 5) : ℝ :=
  Zsqrtd.toReal (d := 3) (by decide) (extremalCoordinates i)

theorem extremal_character : (table .izumiEquivariantization).DimensionCharacter extremalDimension := by
  constructor
  · intro i
    fin_cases i <;> norm_num [extremalDimension, extremalCoordinates, Zsqrtd.toReal_apply] <;>
      positivity
  · have h : ∀ i j, extremalCoordinates i * extremalCoordinates j =
        ∑ k, ((table .izumiEquivariantization i j k : ℕ) : ℤ√3) * extremalCoordinates k := by
      decide
    intro i j
    simpa only [extremalDimension, map_mul, map_sum, map_natCast] using
      congrArg (Zsqrtd.toReal (d := 3) (by decide)) (h i j)

theorem extremal_global_dimension :
    ∑ i, extremalDimension i ^ 2 = 48 + 24 * Real.sqrt 3 := by
  have h : ∑ i, extremalCoordinates i ^ 2 = (⟨48, 24⟩ : ℤ√3) := by decide
  have mapped := congrArg (Zsqrtd.toReal (d := 3) (by decide)) h
  rw [map_sum] at mapped
  simp only [map_pow] at mapped
  simpa only [extremalDimension, Zsqrtd.toReal_apply, Int.cast_ofNat] using mapped

/-- Ordinary dimensions in Rep(A₅) give tighter row bounds than the uniform weight. -/
def rowWeight : Model → Fin 5 → ℕ
  | .repA5 => fun j => (#v[1, 3, 3, 4, 5] : Vector ℕ 5)[j]
  | _ => fun _ => 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- On the published registry the sum of squared spectral radii has a sharp upper bound
and a unique maximizer. -/
theorem sharp_global_dimension (m : Model) :
    (table m).globalFPDim ≤ 48 + 24 * Real.sqrt 3 ∧
    ((table m).globalFPDim = 48 + 24 * Real.sqrt 3 ↔ m = .izumiEquivariantization) := by
  by_cases he : m = .izumiEquivariantization
  · subst m
    have eq : (table .izumiEquivariantization).globalFPDim = ∑ i, extremalDimension i ^ 2 :=
      extremal_character.globalFPDim_eq
    simp [eq, extremal_global_dimension]
  · let b (a : Model) := (table a).rowBound (rowWeight a)
    have cert : ∀ a : Model, a ≠ .izumiEquivariantization →
        (∀ k, 0 < rowWeight a k) ∧
        (∑ i, b a i ^ 2) ≤ 79 := by
      dsimp only [b]
      decide +kernel
    obtain ⟨hw, hsum⟩ := cert m he
    have bound := (table m).globalFPDim_le_sum_rowBound_sq (rowWeight m) hw
    have h' : (table m).globalFPDim ≤ 79 := bound.trans (by exact_mod_cast hsum)
    have hs := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
    have sep : (79 : ℝ) < 48 + 24 * Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg (3 : ℝ)]
    have hstrict := lt_of_le_of_lt h' sep
    exact ⟨hstrict.le, iff_of_false hstrict.ne he⟩

end CatLib.RankFive
