/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:28:46 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Realization
public import CatLib.Models.TambaraYamagami.Dimension
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Frobenius–Perron dimensions of Tambara–Yamagami objects

The group lines have weight `1`, the extra line has weight `Real.sqrt (Fintype.card A)`,
and an arbitrary object is measured by the weighted sum of its homogeneous dimensions.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory
namespace CatLib.TambaraYamagami

variable {A k : Type z} [AddCommGroup A] [DecidableEq A] [Fintype A] [Field k]
    (χ : A → A → kˣ) (τ : k) [IsParameterPair χ τ]

/-- Maps from the simple representative of degree `x` recover the dimension of `V x`. -/
theorem simple_multiplicity (V : Category χ τ) (x : Label A) :
    Module.finrank k ((simpleEquiv χ τ x).rep ⟶ V) =
      Module.finrank k (FusionChannels.Fiber V x) :=
  ((Linear.homCongr k (SimpleClass.repOfIso (line χ τ x)) (Iso.refl V)).trans
    (FusionMultiplicity.homFromLine x V)).finrank_eq

variable [IsAlgClosed k]

/-- The spectral dimension of the representative of degree `x` is the table value `dimension A x`. -/
theorem simple_fpDim (x : Label A) :
    fusionFPDim k (simpleEquiv χ τ x).rep = dimension A x := by
  let e := (Fintype.equivFin (Label A)).symm
  obtain ⟨i, rfl⟩ := e.surjective x
  exact (categoryTable_fpDim k ((recoupling χ τ).numbering e) i).symm.trans
    (by rw [categoryTable_eq, fpDim_eq])

/-- The simple objects have FP dimensions `1` and `Real.sqrt (Fintype.card A)`. -/
@[simp] theorem line_fpDim (x : Label A) : fusionFPDim k (line χ τ x) = dimension A x :=
  (fusionFPDim_iso k (SimpleClass.repOfIso (line χ τ x))).symm.trans (simple_fpDim χ τ x)

/-- Compute `fusionFPDim k V` by adding the dimensions of the group fibres and
weighting the remaining fibre by `Real.sqrt (Fintype.card A)`. -/
theorem fpDim_eq_sum (V : Category χ τ) :
    fusionFPDim k V =
      (∑ a : A, (Module.finrank k (FusionChannels.Fiber V (.grp a)) : ℝ)) +
      Module.finrank k (FusionChannels.Fiber V .duality) * Real.sqrt (Fintype.card A) := by
  let := Fintype.ofEquiv _ (simpleEquiv χ τ)
  rw [fusionFPDim_sum_simples, ← (simpleEquiv χ τ).sum_comp, sum_label]
  simp only [simple_multiplicity, simple_fpDim, dimension_grp, dimension_duality, mul_one]

/-- The category has global FP dimension `2 * (Fintype.card A : ℝ)`. -/
theorem globalFPDim : fusionGlobalFPDim (C := Category χ τ) k = 2 * (Fintype.card A : ℝ) := by
  let e := (Fintype.equivFin (Label A)).symm
  rw [← categoryTable_globalFPDim k ((recoupling χ τ).numbering e), categoryTable_eq, globalFPDim_eq]

end CatLib.TambaraYamagami
