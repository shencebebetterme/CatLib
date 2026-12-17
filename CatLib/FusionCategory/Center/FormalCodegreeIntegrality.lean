/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PivotalIntegrality

public import CatLib.FusionCategory.Center.FormalCodegreeProjector
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Integrality of the pivotal trace of a split projector

Pivotal dimensions are eigenvalues of integral fusion matrices. The trace
of any idempotent equals the dimension of its image, so it too is integral.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped Matrix
namespace CatLib
open FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C)

/-- Formal-codegree divisibility reduces to vanishing of the transfer trace away
from the unit. Its quotient is the dimension of the image of the FP projector. -/
theorem dimension_quotient_eq_dimension_of_transfer_trace (hs : p.IsSpherical) (χ : GrothendieckRing C →+* ℝ)
    (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep))
    (htrace : ∀ i : SimpleClass C, i ≠ fusionUnitClass ℂ →
      quantumDimension ℂ ((transferEnd ℂ p i.rep).f ≫ p.iso.hom.app (inductionEnd (𝟙_ C))) = 0) :
    ∃ Y : C, (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) /
      (fusionGlobalFPDim (C := C) ℂ : ℂ) = pivotalDimension ℂ p Y := by
  classical
  let Z := centralInductionObj ℂ (𝟙_ C)
  let t := underlyingPivotalTrace ℂ p Z
  let u := fusionUnitClass (C := C) ℂ
  have d1 : t (𝟙 Z) = ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
    change quantumDimension ℂ ((𝟙 _) ≫ p.iso.hom.app (inductionEnd (𝟙_ C))) = _
    rw [Category.id_comp]
    change pivotalDimension ℂ p (⨁ fun i : SimpleClass C => (i.rep ⊗ 𝟙_ C) ⊗ i.repᘁ) = _
    rw [pivotalDimension_biproduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [pivotalDimension_tensor, pivotalDimension_tensor, pivotalDimension_unit, mul_one, pow_two]
    exact congrArg (_ * ·) (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm)
  have traceSum : t (fpTransferSum p χ) = ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
    unfold fpTransferSum
    rw [map_sum, Finset.sum_eq_single u, map_smul, transferEnd_unit_rep, d1]
    · have hu : χ (GrothendieckRing.of u.rep) = 1 := by
        rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ), GrothendieckRing.of_unit, map_one]
      rw [hu, Complex.ofReal_one, one_smul]
    · intro i _ hi
      rw [map_smul, show t (transferEnd ℂ p i.rep) = 0 from htrace i hi, smul_zero]
    · simp
  have idem := congrArg Center.Hom.f (fpTransferProjector_idempotent p χ hpos)
  obtain ⟨Y, it⟩ : ∃ Y : C, t (fpTransferProjector p χ) = pivotalDimension ℂ p Y :=
    pivotalTrace_idempotent_eq_dimension ℂ p _ idem
  rw [fpTransferProjector, map_smul, traceSum, smul_eq_mul, mul_comm, ← div_eq_mul_inv] at it
  exact ⟨Y, it⟩

/-- The dimension quotient is integral whenever the nonunit transfer traces vanish. -/
theorem dimension_quotient_of_transfer_trace (hs : p.IsSpherical) (χ : GrothendieckRing C →+* ℝ)
    (hpos : ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep))
    (htrace : ∀ i : SimpleClass C, i ≠ fusionUnitClass ℂ →
      quantumDimension ℂ ((transferEnd ℂ p i.rep).f ≫ p.iso.hom.app (inductionEnd (𝟙_ C))) = 0) :
    IsIntegral ℤ ((∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) /
      (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  obtain ⟨Y, eq⟩ := dimension_quotient_eq_dimension_of_transfer_trace p hs χ hpos htrace
  rw [eq]
  exact pivotalDimension_isIntegral ℂ p Y

end CatLib
