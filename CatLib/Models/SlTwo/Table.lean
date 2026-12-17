/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:36:15 +08:00
-/
module

public import CatLib.Models.SlTwo.Verlinde
public import CatLib.FusionRing.Table.CharacterAssociativity
public import CatLib.FusionRing.Table.Spectral
import Mathlib.Algebra.Group.Pi.Units

/-! # The affine sl₂ fusion table and its spectral dimensions at every level -/

@[expose] public section
namespace CatLib.SlTwo

/-- The numbered level-k table in increasing order of the highest weights. -/
abbrev table (k : ℕ) : FusionTable (k + 1) := fusion k

/-- Sine orthogonality gives an invertible real matrix, also at level zero. -/
theorem isUnit_sineMatrix (k : ℕ) : IsUnit (sineMatrix k : Matrix _ _ ℝ) := by
  have h : (sineMatrix k : Matrix _ _ ℝ) * (sineMatrix k : Matrix _ _ ℝ) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [sineMatrix_symm k j] using sineMatrix_orthog k i j
  exact ⟨⟨_, _, h, h⟩, rfl⟩

/-- The x-th character is the corresponding S-column normalized at the vacuum. -/
noncomputable def characters (k : ℕ) : Matrix (Weight k) (Weight k) ℝ :=
  fun i x => sMatrix k i x / qdim k x

theorem isUnit_characters (k : ℕ) : IsUnit (characters k) := by
  let d (x : Weight k) : ℝ := (sineMatrix k 0 0 * qdim k x)⁻¹
  have hd : IsUnit (Matrix.diagonal d) := by
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro x
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (mul_ne_zero (sineMatrix_zero_zero_ne_zero k)
      (qdim_pos k x).ne'))
  have he : characters k = (sineMatrix k : Matrix _ _ ℝ) * Matrix.diagonal d := by
    ext i x
    simp [characters, sMatrix, d, div_eq_mul_inv, mul_assoc, mul_comm]
  exact he ▸ (isUnit_sineMatrix k).mul hd

theorem characters_mul (k : ℕ) (i j x : Weight k) :
    characters k i x * characters k j x = ∑ a, (table k i j a : ℝ) * characters k a x := by
  simp only [characters, table, ← mul_div_assoc, ← Finset.sum_div]
  field_simp [(qdim_pos k x).ne']
  linear_combination character_law k i j x

/-- With vacuum 0 and all labels self-dual, the coefficients satisfy CatLib's based-ring laws. -/
theorem table_laws (k : ℕ) : (table k).Laws 0 id := by
  refine ⟨fusion_zero_left k, fusion_zero_right k, fun _ => rfl, ?_, fusion_comm k, ?_⟩
  · intro i j
    simpa only [id_eq, eq_comm] using fusion_zero_out k i j
  · exact FusionTable.assoc_of_characters _ _ (isUnit_characters k) (characters_mul k)

/-- The vacuum column is the positive dimension character. -/
theorem dimensionCharacter (k : ℕ) : (table k).DimensionCharacter (qdim k) where
  positive := qdim_pos k
  map_mul i j := by simpa only [sMatrix_zero_right, qdim_zero, one_mul] using character_law k i j 0

theorem fpDim_eq (k : ℕ) (i : Weight k) : (table k).fpDim i = qdim k i :=
  (dimensionCharacter k).fpDim_eq i

theorem globalFPDim_eq (k : ℕ) : (table k).globalFPDim =
    ((k : ℝ) + 2) / (2 * Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2) :=
  ((dimensionCharacter k).globalFPDim_eq).trans (sum_qdim_sq k)

end CatLib.SlTwo
