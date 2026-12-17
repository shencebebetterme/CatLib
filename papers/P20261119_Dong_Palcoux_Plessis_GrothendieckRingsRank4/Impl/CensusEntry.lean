/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Relabeling
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryCorrectness
public import CatLib.FusionCategory.Dimension.CasimirSpectrum
public import CatLib.Classification.RankFour.DimensionCutoff

/-! # Entering the bounded ordinary census from a fusion category

The positive FP character bounds all four leading minors of the shifted
Casimir. Renumbering the simples places the tensor in the canonical slice
without any hypothesis about the choice of basis.
-/

@[expose] public section

namespace Papers.Rank4

open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

private theorem positive_minors (A : Matrix (Fin 4) (Fin 4) ℤ)
    (h : (A.map ((↑) : ℤ → ℝ)).PosDef) :
    0 < A 0 0 ∧ 0 < minor2 A 0 1 0 1 ∧ 0 < minor3 A 0 1 2 0 1 2 ∧ 0 < det4 A := by
  let R := A.map ((↑) : ℤ → ℝ)
  have sub {k : ℕ} (hk : k ≤ 4) := (h.submatrix (Fin.castLE_injective hk)).det_pos
  have h₁ := sub (by decide : 1 ≤ 4)
  have h₂ := sub (by decide : 2 ≤ 4)
  have h₃ := sub (by decide : 3 ≤ 4)
  rw [Matrix.det_fin_one] at h₁
  rw [Matrix.det_fin_two] at h₂
  rw [Matrix.det_fin_three] at h₃
  have t₁ : 0 < R 0 0 := h₁
  have t₂ : 0 < minor2 R 0 1 0 1 := h₂
  have t₃ : 0 < minor3 R 0 1 2 0 1 2 := by
    change 0 < R 0 0 * R 1 1 * R 2 2 - R 0 0 * R 1 2 * R 2 1 -
      R 0 1 * R 1 0 * R 2 2 + R 0 1 * R 1 2 * R 2 0 +
      R 0 2 * R 1 0 * R 2 1 - R 0 2 * R 1 1 * R 2 0 at h₃
    dsimp only [minor3, minor2]
    linarith
  have t₄ : 0 < det4 R := by rw [det4_eq_det]; exact h.det_pos
  have ht : 0 < R 0 0 ∧ 0 < minor2 R 0 1 0 1 ∧ 0 < minor3 R 0 1 2 0 1 2 ∧ 0 < det4 R :=
    ⟨t₁,t₂,t₃,t₄⟩
  dsimp only [R,det4,minor2,minor3, Matrix.map_apply] at ht ⊢
  exact_mod_cast ht

theorem belowCutoff_of_globalFPDim {t : FusionTable 4} (ht : t.Laws 0 id)
    (p : Parameters) (hp : ∀ i j k, p.tensor i j k = (t i j k : ℤ))
    (limit : ℤ) (hD : t.globalFPDim < limit) : belowCutoff p limit = true := by
  let A : Matrix (Fin 4) (Fin 4) ℤ := fun i j => (if i=j then limit else 0) - p.casimir i j
  have cast (i j : Fin 4) : (p.casimir i j : ℝ) = t.realCasimir i j := by
    simp only [Parameters.casimir, FusionTable.realCasimir, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, hp, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      FusionTable.characterMatrix]
  have hA : A.map ((↑) : ℤ → ℝ) = Matrix.diagonal (fun _ : Fin 4 => (limit : ℝ)) - t.realCasimir := by
    ext i j
    change (((if i=j then limit else 0) - p.casimir i j : ℤ) : ℝ) = _
    rw [Int.cast_sub, cast, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases h : i=j <;> simp [h]
  exact decide_eq_true (positive_minors A (hA ▸ ht.posDef_casimir_shift hD))

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The parameter table in some unit-first numbering of any self-dual rank-four
category below the chosen FP dimension cutoff occurs in the ordinary census. -/
theorem exists_mem_ordinaryCensus_of_cutoff (bound : ℕ) (limit : ℤ)
    (size : (limit : ℝ) ≤ ((bound : ℝ)+1)^2) (sd : SelfDualSimples C)
    (base : Fin 4 ≃ SimpleClass C) (hu : base 0 = fusionUnitClass ℂ)
    (hD : fusionGlobalFPDim (C := C) ℂ < limit) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0 = fusionUnitClass ℂ ∧
      Parameters.read (ordinaryTensor e) ∈ ordinaryCensus bound limit := by
  let p := Parameters.read (ordinaryTensor base)
  obtain ⟨k,hk⟩ := exists_canonical_relabel p
  let e := (labelPerm k).trans base
  have he : e 0 = fusionUnitClass ℂ := by simpa [e, labelPerm_zero] using hu
  let q := Parameters.read (ordinaryTensor e)
  have hq : q = relabel k p := by
    rw [← read_permuted_tensor]
    change Parameters.read _ = Parameters.read _
    congr 1
    funext i j l
    change ordinaryTensor base (labelPerm k i) (labelPerm k j) (labelPerm k l) = _
    rw [show p.tensor = ordinaryTensor base from read_ordinaryTensor sd base hu]
  have can : canonical q = true := hq ▸ hk
  let t := categoryTable ℂ e
  have fixed (i) : fusionDualClass ℂ (e i) = e i := by
    let := simple_rightDual ℂ (e i).rep
    exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd (e i)))).symm
  have laws : t.Laws 0 id := by
    simpa [← he, fixed, Function.id_def, t] using categoryTable_laws ℂ e
  have table (i j l : Fin 4) : q.tensor i j l = (t i j l : ℤ) := by
    rw [show q.tensor = ordinaryTensor e from read_ordinaryTensor sd e he]
    rfl
  have htD : t.globalFPDim < limit := (categoryTable_globalFPDim ℂ e).trans_lt hD
  have entry (i j l : Fin 4) : (t i j l : ℤ) ∈ entryDomain bound :=
    mem_entryDomain.mpr ⟨by positivity, by
      have le := laws.coefficient_le_fpDim i j l
      have sq := Finset.single_le_sum (f := fun n => (t.fpDim n)^2)
        (fun n _ => sq_nonneg _) (Finset.mem_univ i)
      change (t.fpDim i)^2 ≤ t.globalFPDim at sq
      suffices t i j l ≤ bound by exact_mod_cast this
      by_contra! bad
      have lower : (bound : ℝ)+1 ≤ t i j l := by exact_mod_cast bad
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ bound+1) (lower.trans le) 2
      linarith⟩
  have dom : (ordinaryDomains bound).Admits q :=
    ⟨entry 1 1 1, entry 1 1 2, entry 1 1 3, entry 1 2 2, entry 1 2 3,
     entry 1 3 3, entry 2 2 2, entry 2 2 3, entry 2 3 3, entry 3 3 3⟩
  have diag : (q.casimir 1 1 : ℝ) < limit := ((q.casimir_bounds laws table).1 1).trans_lt htD
  have intDiag : q.casimir 1 1 < limit := by exact_mod_cast diag
  rw [Parameters.casimir_one_one] at intDiag
  refine ⟨e,he,(mem_ordinaryCensus ..).mpr ⟨dom,canonical_minimum can,?_,?_,can,?_⟩⟩
  · change q.a^2 ≤ rowBudget limit q.b q.c q.d q.e q.f
    unfold rowBudget
    omega
  · rw [show q.tensor = ordinaryTensor e from read_ordinaryTensor sd e he]
    exact ordinaryTensor_associative e
  · exact belowCutoff_of_globalFPDim laws q table limit (by simpa using htD)

/-- The parameter table in some unit-first numbering of any self-dual rank-four
category of FP dimension below 1000 occurs in the enumerated ordinary list. -/
theorem exists_mem_ordinaryCensus (sd : SelfDualSimples C)
    (base : Fin 4 ≃ SimpleClass C) (hu : base 0 = fusionUnitClass ℂ)
    (hD : fusionGlobalFPDim (C := C) ℂ < 1000) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0 = fusionUnitClass ℂ ∧
      Parameters.read (ordinaryTensor e) ∈ ordinaryCensus 31 1000 :=
  exists_mem_ordinaryCensus_of_cutoff 31 1000 (by norm_num) sd base hu (by simpa using hD)

end Papers.Rank4
