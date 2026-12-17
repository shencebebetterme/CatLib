/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:47:07 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.FusionRing.Table.CodegreeMatrix
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.NumberTheory.FiniteProductSpan
public import CatLib.FusionCategory.Sphericalization.SelfDual

/-! # The full-degree Frobenius–Perron field -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory IntermediateField
open scoped Classical IntermediateField
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The ordinary simple dimensions span a finite field. Its degree is
bounded by the number of distinct simple dimensions, and it contains the
global Frobenius–Perron dimension. -/
theorem simplePerronField_bounds :
    let d (i : SimpleClass C) := (fusionFPDim ℂ i.rep : ℂ)
    let L := adjoin ℚ (Set.range d)
    FiniteDimensional ℚ L ∧ Module.finrank ℚ L ≤ Fintype.card (Set.range d) ∧
      ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ ≤ L := by
  let d (i : SimpleClass C) : ℂ := fusionFPDim ℂ i.rep
  let L := adjoin ℚ (Set.range d)
  let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
  let V := Submodule.span ℚ (Set.range d)
  have unit : d (fusionUnitClass ℂ) = 1 := by
    have he := fusionObjectClass_iso ℂ (fusionUnitClassRepIso (C := C) ℂ)
    dsimp [d]
    rw [fusionFPDim_eq_basedRing, he, ← fusionFPDim_eq_basedRing, fusionFPDim_unit]
    norm_num
  have mul (i j : SimpleClass C) : d i * d j ∈ V := by
    have h := congrArg ((↑) : ℝ → ℂ) (fusionFPDim_simple_character.2 i j)
    push_cast at h
    rw [show d i * d j = _ from h]
    apply V.sum_mem
    intro k _
    simpa [Algebra.smul_def, d] using V.smul_mem (fusionMultiplicity ℂ i.rep j.rep k.rep : ℚ)
      (Submodule.subset_span (Set.mem_range_self k) : d k ∈ V)
  let a : Set.range d → ℂ := Subtype.val
  have range_eq : Set.range a = Set.range d := Subtype.range_coe
  have bnd := CatLib.adjoin_finite_of_products ℚ a (Submodule.subset_span (by rw [range_eq]; exact ⟨_, unit⟩)) (by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    rw [range_eq]; exact mul i j)
  rw [range_eq] at bnd
  let : FiniteDimensional ℚ L := bnd.1
  have dim : fusionGlobalFPDim (C := C) ℂ = ∑ i : SimpleClass C, fusionFPDim ℂ i.rep ^ 2 := by
    unfold fusionGlobalFPDim; congr 1; ext; simp
  have inc : K ≤ L := by
    apply adjoin_simple_le_iff.mpr
    rw [dim, Complex.ofReal_sum]
    apply L.sum_mem
    intro i _
    rw [Complex.ofReal_pow]
    exact L.pow_mem (subset_adjoin ℚ _ ⟨i, rfl⟩) 2
  have bound : Module.finrank ℚ L ≤ Fintype.card (Set.range d) := bnd.2
  exact ⟨bnd.1, bound, inc⟩

/-- When the degree of the global FP dimension equals the rank, every
simple FP dimension belongs to its field, and all simples are self-dual. -/
theorem perronField_of_full_degree
    (full : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = Fintype.card (SimpleClass C)) :
    (∀ i : SimpleClass C, (fusionFPDim ℂ i.rep : ℂ) ∈ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯) ∧
      SelfDualSphericalization.SelfDualSimples C := by
  let d (i : SimpleClass C) : ℂ := fusionFPDim ℂ i.rep
  let L := adjoin ℚ (Set.range d)
  let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
  obtain ⟨finite, bound, inc⟩ := simplePerronField_bounds (C := C)
  let : FiniteDimensional ℚ L := finite
  have eq : K = L := eq_of_le_of_finrank_le inc ((bound.trans (Fintype.card_range_le d)).trans_eq full.symm)
  have cards : Fintype.card (SimpleClass C) = Fintype.card (Set.range d) :=
    le_antisymm ((full ▸ finrank_le_of_le_right inc).trans bound) (Fintype.card_range_le d)
  have inj : Function.Injective d := by
    have hr := (Fintype.bijective_iff_surjective_and_card (Set.rangeFactorization d)).mpr
      ⟨Set.rangeFactorization_surjective, cards⟩
    exact fun _ _ h => hr.injective (Subtype.ext h)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · change d i ∈ K
    rw [eq]
    exact subset_adjoin ℚ _ ⟨i, rfl⟩
  · let e := (Fintype.equivFin (SimpleClass C)).symm
    have same := (categoryTable_laws ℂ e).fpDim_dual (e.symm i)
    simp only [categoryTable_fpDim, Equiv.apply_symm_apply] at same
    have fixed : i = fusionDualClass ℂ i := inj (congrArg ((↑) : ℝ → ℂ) same.symm)
    let := simple_rightDual ℂ i.rep
    exact SimpleClass.of_eq_iff.mp ((SimpleClass.of_rep _).trans fixed)

end CatLib
