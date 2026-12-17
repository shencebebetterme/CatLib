/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:22:42 +08:00
-/
module

public import CatLib.Modular.DatumOfRibbon
public import CatLib.Modular.DimensionQuotient

/-! # Signed Galois permutations of modular categories

Coste and Gannon, *Remarks on Galois symmetry in rational conformal field
theories* (1994). First move the characters, which uses only the integral
row ring. Pairing columns against dual rows then determines the sign for
either choice of square root of the global dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] (D : ModularDatum k I)
local notation "S" => D.S
local notation "d" => D.S D.vacuum

/-- Different columns define different characters `i ↦ S i a / d a`,
where `d a = S 0 a` is the vacuum entry of column `a`. -/
theorem column_ext {a b : I} (h : ∀ i, S i a / d a = S i b / d b) : a = b := by
  apply eq_of_rows_on_line D.invertible_S (a := d a) (b := d b) (v := fun i => S i b / d b)
  · intro i
    rw [← h, D.symmetric.apply i a, mul_div_cancel₀ _ (D.dim_ne_zero _)]
  · intro i
    rw [D.symmetric.apply i b, mul_div_cancel₀ _ (D.dim_ne_zero _)]

/-- Automorphisms act on the fusion characters by a permutation `π`
satisfying `σ (S i a / d a) = S i (π a) / d (π a)`. -/
theorem galois_columns (σ : k ≃+* k) :
    ∃ π : Equiv.Perm I, ∀ a i, σ (S i a / d a) = S i (π a) / d (π a) := by
  have move (a : I) : ∃ b, ∀ i, σ (S i a / d a) = S i b / d b := by
    refine ModularDimension.exists_column D (fun i => σ (S i a / d a)) ?_ ?_
    · intro zero
      simpa [D.dim_ne_zero] using congrFun zero D.vacuum
    · intro i j
      have h := D.normalizedFusionCharacter i j a
      have e : S i a / d a * (S j a / d a) =
          ∑ l, (D.based.coeff i j l : k) * (S l a / d a) := by
        simp_rw [← mul_div_assoc, ← Finset.sum_div, h]
        ring
      simpa only [map_mul, map_sum, map_intCast] using congrArg σ e
  choose π h using move
  have inj : Function.Injective π := by
    intro a b eq
    apply D.column_ext
    intro i
    apply σ.injective
    rw [h, h, eq]
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp inj), h⟩

/-- For `s = S / δ` with `δ² = ∑ a, d a ^ 2`, one has
`σ (s i a) = ε a * s i (π a)` with one sign per column. -/
theorem galois_signed_permutation {δ : k} (hδ : δ ^ 2 = ∑ a, d a ^ 2)
    (σ : k ≃+* k) :
    ∃ π : Equiv.Perm I, ∃ ε : I → k, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ a i, σ (S i a / δ) = ε a * (S i (π a) / δ) := by
  obtain ⟨π, hπ⟩ := D.galois_columns σ
  have nz : δ ≠ 0 := by
    have h := D.globalDimension_mul_inverseVacuum
    intro e
    rw [← hδ, e] at h
    simp at h
  let ε (a : I) := σ (d a / δ) / (d (π a) / δ)
  have scaled (a i : I) : σ (S i a / δ) = ε a * (S i (π a) / δ) := by
    rw [show S i a / δ = S i a / d a * (d a / δ) by field_simp [D.dim_ne_zero],
      map_mul, hπ]
    dsimp only [ε]
    field_simp [D.dim_ne_zero]
  have orth (a : I) : ∑ i, S i a / δ * (S (D.based.dual i) a / δ) = 1 := by
    have h := congrArg (fun M : Matrix I I k => M a a)
      (D.S.nonsing_inv_mul (D.S.isUnit_iff_isUnit_det.mp D.invertible_S))
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [D.inverseEntry_eq_dual, ← hδ]
    ring
  refine ⟨π, ε, fun a => sq_eq_one_iff.mp ?_, scaled⟩
  calc
    ε a ^ 2 = ε a ^ 2 * ∑ i, S i (π a) / δ * (S (D.based.dual i) (π a) / δ) := by
      rw [orth, mul_one]
    _ = σ (∑ i, S i a / δ * (S (D.based.dual i) a / δ)) := by
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, scaled, scaled]
      ring
    _ = 1 := by rw [orth, map_one]

end CatLib.ModularDatum

namespace CatLib.FusionCenter
open CategoryTheory
open scoped Classical

/-- Coste–Gannon symmetry for the ribbon traces of double braidings.
If `δ² = dim(C)`, then `σ (S i a / δ) = ε a * (S i (π a) / δ)`. -/
theorem ribbon_galois_signed_permutation (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k) {δ : k}
    (hδ : δ ^ 2 = ∑ a, ribbonSimpleDimensionOver k r a ^ 2) (σ : k ≃+* k) :
    ∃ π : Equiv.Perm (SimpleClass C), ∃ ε : SimpleClass C → k,
      (∀ a, ε a = 1 ∨ ε a = -1) ∧ ∀ a i,
        σ (r.sMatrix k i a / δ) = ε a * (r.sMatrix k i (π a) / δ) := by
  apply (modularDatumOfRibbon k r hm).galois_signed_permutation _ σ
  change δ ^ 2 = ∑ a, r.sMatrix k (fusionUnitClass k) a ^ 2
  simpa only [sMatrix_vacuum_over] using hδ

end CatLib.FusionCenter
