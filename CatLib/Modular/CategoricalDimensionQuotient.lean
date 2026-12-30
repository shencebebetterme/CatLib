/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module
public import CatLib.TensorCategory.Premodular

public import CatLib.Modular.CategorificationLabels
public import CatLib.Modular.DimensionQuotient
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionCategory.Center.Trace

/-! # The modular quotient for categorical dimensions

The categorification identifies the Verlinde coefficients with tensor
multiplicities, and its vacuum row with traces of identity ribbons.
-/

@[expose] public section

namespace CatLib.ModularDimension
open CatLib.FusionCenter

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] {I : Type*} [Fintype I] [DecidableEq I]
    {D : ModularDatum ℂ I} (Q : D.Categorification C)

omit [Fintype (SimpleClass C)] in
/-- The actual categorical S-matrix has simple ribbon dimensions in its vacuum row. -/
theorem sMatrix_vacuum (r : RibbonStructure C) (i : SimpleClass C) :
    r.sMatrix ℂ (fusionUnitClass ℂ) i = ribbonTrace ℂ r i.rep (𝟙 _) := by
  let := AdmitsFusion.ofExisting ℂ C
  exact (TensorCategory.sMatrix_unit_left ℂ r.θ i).trans
    (TensorCategory.endScalar_eq_unitEndEquiv ℂ _)

omit [Fintype (SimpleClass C)] in
private theorem vacuum_entry (i : I) :
    D.S D.vacuum i = ribbonTrace ℂ Q.ribbon (Q.indices i).rep (𝟙 _) := by
  rw [← Q.sMatrix_eq,vacuum_label Q,sMatrix_vacuum]

/-- The quotient of the genuine sum of squared ribbon dimensions by the
spectral Frobenius–Perron dimension is integral over ℤ. The character
hypothesis is stated on the tensor multiplicities of the category. -/
theorem category_quotient_isIntegral (f : SimpleClass C → ℝ) (hpos : ∀ i, 0 < f i)
    (hmul : ∀ i j, f i * f j = ∑ k, (fusionMultiplicity ℂ i.rep j.rep k.rep : ℝ)*f k) :
    IsIntegral ℤ ((∑ i : SimpleClass C, ribbonTrace ℂ Q.ribbon i.rep (𝟙 _) ^ 2) /
      (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  let e := (Fintype.equivFin (SimpleClass C)).symm
  have hd : (categoryTable ℂ e).DimensionCharacter (fun i => f (e i)) := by
    refine ⟨fun i => hpos _, fun i j => ?_⟩
    rw [hmul]
    exact (Equiv.sum_comp e _).symm
  have hfp : fusionGlobalFPDim (C := C) ℂ = ∑ i : I, f (Q.indices i)^2 := by
    rw [← categoryTable_globalFPDim ℂ e, FusionTable.globalFPDim]
    simp only [hd.fpDim_eq]
    exact (Equiv.sum_comp e (fun i => f i^2)).trans (Equiv.sum_comp Q.indices _).symm
  have hnum : (∑ i : SimpleClass C, ribbonTrace ℂ Q.ribbon i.rep (𝟙 _) ^ 2) =
      ∑ i : I, D.S D.vacuum i ^ 2 := by
    simp_rw [vacuum_entry Q]
    exact (Equiv.sum_comp Q.indices _).symm
  rw [hnum,hfp]
  push_cast
  apply dimension_quotient_isIntegral D _ (fun i => hpos (Q.indices i))
  intro i j
  simp_rw [coeff_eq_multiplicity Q]
  push_cast
  rw [hmul]
  exact (Equiv.sum_comp Q.indices _).symm

end CatLib.ModularDimension
