/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:29:24 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FrobeniusPerron
public import CatLib.FusionCategory.Grothendieck.RankTwo
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionRing.RankTwo.Dimensions

/-! # Dimension criteria for rank-two fusion categories -/

@[expose] public section
noncomputable section

namespace CatLib.RankTwo

open CategoryTheory

section Categories

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  (e : Fin 2 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass k)

include hu in
theorem category_table_normal_form :
    categoryTable k e = table (categoryTable k e 1 1 1) :=
  table_normal_form (by simpa only [← hu, Equiv.symm_apply_apply] using categoryTable_laws k e)

include hu in
theorem category_globalFPDim :
    FusionCategory.globalFPDim k C = 2 + (categoryTable k e 1 1 1 : ℝ) *
      simpleDimension (categoryTable k e 1 1 1) := by
  rw [FusionCategory.globalFPDim, ← categoryTable_globalFPDim k e]
  exact (congrArg FusionTable.globalFPDim (category_table_normal_form k e hu)).trans (table_globalFPDim _)

include hu in
theorem category_rational_iff : (∃ q : ℚ, FusionCategory.globalFPDim k C = q) ↔
    categoryTable k e 1 1 1 = 0 := by
  rw [FusionCategory.globalFPDim, ← categoryTable_globalFPDim k e, category_table_normal_form k e hu,
    globalFPDim_rational_iff]
  rfl

include hu in
theorem category_weaklyIntegral_iff :
    IsWeaklyIntegralFusion (C := C) k ↔ categoryTable k e 1 1 1 = 0 := by
  have hD := categoryTable_globalFPDim k e
  rw [category_table_normal_form k e hu] at hD
  constructor
  · rintro ⟨z, hz⟩
    apply (globalFPDim_rational_iff _).mp
    exact ⟨z, by simpa using hD.trans hz⟩
  · intro hc
    exact ⟨2, by rw [← hD, hc, table_globalFPDim]; norm_num⟩

include hu in
/-- Identify the actual integral ring and its distinguished generator in the numbering
used to compute the FP dimensions. -/
theorem category_equiv_of_coefficient :
    ∃ f : K (categoryTable k e 1 1 1) ≃+* GrothendieckRing C,
      f QuadraticAlgebra.omega = GrothendieckRing.of (e 1).rep := by
  classical
  let B := simpleBasis (C := C) k
  have hu' : B (e 0) = 1 := by
    rw [show B (e 0) = GrothendieckRing.of (e 0).rep from simpleBasis_apply .., hu,
      GrothendieckRing.of_iso (fusionUnitClassRepIso (C := C) k), GrothendieckRing.of_unit]
  rw [← show B (e 1) = GrothendieckRing.of (e 1).rep from simpleBasis_apply ..]
  apply equiv_of_square B (e 0) (e 1) (e.injective.ne (by decide)) _ hu' _
  · rw [show B (e 1) = GrothendieckRing.of (e 1).rep from simpleBasis_apply ..,
      categoryTable_grothendieck_mul k e, Fin.sum_univ_two]
    have hcoeff : categoryTable k e 1 1 0 = 1 := by
      rw [category_table_normal_form k e hu]; rfl
    simp only [hcoeff, Nat.cast_one, one_smul]
    rw [← show B (e 0) = GrothendieckRing.of (e 0).rep from simpleBasis_apply .., hu']
  · intro i
    obtain ⟨a, rfl⟩ := e.surjective i
    fin_cases a <;> simp

omit [IsAlgClosed k] in
private theorem unit_numbering (hr : Fintype.card (SimpleClass C) = 2) :
    ∃ f : Fin 2 ≃ SimpleClass C, f 0 = fusionUnitClass k := by
  let l := (Fintype.equivFinOfCardEq hr).symm
  exact ⟨(Equiv.swap 0 (l.symm (fusionUnitClass k))).trans l, by simp⟩

/-- Every weakly integral rank-two fusion category has the based Grothendieck ring
of parity-graded vector spaces. -/
theorem weaklyIntegral_classification (hr : Fintype.card (SimpleClass C) = 2)
    (h : IsWeaklyIntegralFusion (C := C) k) :
    ∃ (x : SimpleClass C) (f : K 0 ≃+* GrothendieckRing C),
      x ≠ fusionUnitClass k ∧ f QuadraticAlgebra.omega = GrothendieckRing.of x.rep := by
  obtain ⟨l, hl⟩ := unit_numbering k hr
  have hn := (category_weaklyIntegral_iff k l hl).mp h
  have hf := category_equiv_of_coefficient k l hl
  rw [hn] at hf
  obtain ⟨f, hf⟩ := hf
  exact ⟨l 1, f, hl ▸ l.injective.ne (by decide : (1 : Fin 2) ≠ 0), hf⟩

/-- For rank two, rational global FP dimension already implies weak integrality. -/
theorem rational_globalFPDim_iff_weaklyIntegral (hr : Fintype.card (SimpleClass C) = 2) :
    (∃ q : ℚ, FusionCategory.globalFPDim k C = q) ↔ IsWeaklyIntegralFusion (C := C) k := by
  obtain ⟨l, hl⟩ := unit_numbering k hr
  exact (category_rational_iff k l hl).trans (category_weaklyIntegral_iff k l hl).symm

/-- Below 4 + 2√2 the two published rings already exhaust all rank-two categories. -/
theorem classification_below_cutoff (hr : Fintype.card (SimpleClass C) = 2)
    (h : FusionCategory.globalFPDim k C < 4 + 2 * Real.sqrt 2) :
    ∃ (x : SimpleClass C) (n : ℕ) (f : K n ≃+* GrothendieckRing C),
      n ≤ 1 ∧ x ≠ fusionUnitClass k ∧ f QuadraticAlgebra.omega = GrothendieckRing.of x.rep := by
  obtain ⟨l, hl⟩ := unit_numbering k hr
  rw [FusionCategory.globalFPDim, ← categoryTable_globalFPDim k l, category_table_normal_form k l hl,
    globalFPDim_lt_cutoff_iff] at h
  obtain ⟨f, hf⟩ := category_equiv_of_coefficient k l hl
  exact ⟨l 1, _, f, h, hl ▸ l.injective.ne (by decide : (1 : Fin 2) ≠ 0), hf⟩

end Categories
end CatLib.RankTwo
