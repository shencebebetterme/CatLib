/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:37:50 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointTensor
public import CatLib.FusionCategory.ClosedSimplePositivity
public import CatLib.FusionCategory.Witt.Positive
public import CatLib.Models.WZW.Positive
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Dimension.Gap

/-! # The two unitary phases of adjoint SU(3) at level four

The dimension of the generator is one plus twice the real part of its
twist. The five dimension formulas therefore detect positivity purely
from the generator. Among the six primitive seventh roots this picks
out the original quantum group phase and its inverse, in arbitrary universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory FusionCenter TensorCategory WZW.SpecialLinearThree
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

/-- The integral sector inherits positivity from the WZW sine-product dimensions. -/
theorem standard_positive :
    letI := BraidedFusionCategory.ofExisting ℂ standard.C
    PositiveRibbon standard.ribbon := by
  let := BraidedFusionCategory.ofExisting ℂ standard.C
  let := Fintype.ofEquiv (Fin 15) labels
  exact Fermionic.restricted_positive integral (WZW.quantumModel_positive typeA 4)

/-- The preferred positive model is the original quantum group category. -/
abbrev positiveModel : RibbonModel := standard

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
local notation "q" => twistScalar ℂ r (e 3)
local notation "d" => ribbonSimpleDimensionOver ℂ r
include h

/-- A single phase detects positivity of every ribbon dimension. -/
theorem positive_iff_phase : PositiveRibbon r ↔ 0 < Complex.re q := by
  have u := Complex.norm_eq_one_of_pow_eq_one (primitive h r).pow_eq_one (by decide)
  let x : ℝ := 1 + 2 * Complex.re q
  have dim3 : d (e 3) = (x : ℂ) := by
    rw [dim h r,Complex.inv_eq_conj u,add_assoc,Complex.add_conj]
    simp [x]
  constructor
  · intro p
    have ge := one_le_fusionFPDim_of_nonzero ℂ (e 3).rep (Simple.not_isZero _)
    have ne : d (e 3) ≠ 1 := (pivotal_ne h _ r.isSpherical).2.1
    have eq : x = fusionFPDim ℂ (e 3).rep := Complex.ofReal_injective
      (dim3.symm.trans (p (e 3)))
    have gt : 1 < x := lt_of_le_of_ne (eq.symm ▸ ge) fun a => ne
      (dim3.trans (by rw [← a,Complex.ofReal_one]))
    unfold x at gt
    linarith
  · intro pos
    have gt : 1 < x := by unfold x; linarith
    have lp : 0 < x := by linarith
    obtain ⟨a,b,_⟩ := dimensions h r
    apply (positiveRibbon_iff r).mpr
    intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    change ∃ y : ℝ, 0 < y ∧ d (e i) = (y : ℂ)
    fin_cases i
    · exact ⟨1,one_pos,(pivotal_unit h _).trans Complex.ofReal_one.symm⟩
    · exact ⟨x^2-1,by nlinarith,a.trans (by rw [dim3]; push_cast; rfl)⟩
    · exact ⟨x^2-x,by nlinarith,b.trans (by rw [dim3]; push_cast; rfl)⟩
    · exact ⟨x,lp,dim3⟩
    · exact ⟨x,lp,(dim_four h r).trans dim3⟩

theorem pseudoUnitary_iff_phase : IsPseudoUnitary C ↔ 0 < Complex.re q := by
  rw [← positive_iff_phase h r,pseudoUnitary_iff_positiveRibbon]
  let := unique_pivot h
  let := RibbonStructure.subsingleton_of_unique_pivot C
  exact ⟨fun ⟨s,p⟩ => (Subsingleton.elim s r) ▸ p,fun p => ⟨r,p⟩⟩

end

theorem positiveModel_phase : 0 < (ribbonInvariant positiveModel).re := by
  let := BraidedFusionCategory.ofExisting ℂ standard.C
  exact (positive_iff_phase standard.table_eq standard.ribbon).mp standard_positive

/-- The identity automorphism already has positive phase. -/
theorem positive_conjugate :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, 0 < (ribbonInvariant (model σ.toRingEquiv)).re := by
  refine ⟨AlgEquiv.refl,?_⟩
  rw [model_twist]
  exact positiveModel_phase

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
local notation "q" => twistScalar ℂ r (e 3)
include h

/-- The two positive phases are exactly the phase of the chosen model
and its inverse. Both orientations carry the same underlying tensor class. -/
theorem positive_phases :
    0 < Complex.re q ↔ q = ribbonInvariant positiveModel ∨ q = (ribbonInvariant positiveModel)⁻¹ := by
  let := BraidedFusionCategory.ofExisting ℂ positiveModel.C
  have pos := (pseudoUnitary_iff_phase positiveModel.table_eq positiveModel.ribbon).mpr
    positiveModel_phase
  rw [← pseudoUnitary_iff_phase h r,isPseudoUnitary_iff_globalDim,
    ← categoryTable_globalFPDim ℂ e,h,← show categoryTable ℂ positiveModel.labels = rule from positiveModel.table_eq,
    categoryTable_globalFPDim,← (isPseudoUnitary_iff_globalDim _).mp pos]
  exact global_dimension_eq_iff h positiveModel.table_eq r positiveModel.ribbon

end CatLib.AdjointThreeFour
