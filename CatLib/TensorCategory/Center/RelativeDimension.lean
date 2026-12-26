/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:00:13 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.Center.RelativeDimensionFinite
public import CatLib.TensorCategory.Center.RelativeDimensionWeight
public import CatLib.TensorCategory.Center.RelativeRigid
public import CatLib.TensorCategory.Center.Dimension

/-!
# Relative centers and the dimension ratio in EGNO 7.17.6

The right adjoint to the relative forgetful functor gives two computations
of the dimension of the induction of the unit. Their equality gives the
product formula. When restriction of half-braidings is dominant, applying
the integrality theorem of §6.2 to restriction proves the Lagrange ratio.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter

open CategoryTheory MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D)
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {I : D ⥤ RelativeCenter F}
    (adj : forget F ⊣ I)
    (e : ∀ X V : D, (X ⟶ (I.obj V).1) ≃ₗ[k] (F ⋙ tensorLeft X ⟶ F ⋙ tensorRight V))

include adj e

/-- Relative induction multiplies object dimensions by the dimension of the source. -/
theorem fpDim_induction (V : D) :
    letI := finiteTensorOfAdjunction k F adj
    fpDim k (I.obj V) = globalFPDim k C * fpDim k V := by
  let := finiteTensorOfAdjunction k F adj
  let := forget_isTensorFunctor k F
  let q := IsTensorFunctor.toQuasiTensorStructure k (forget F)
  exact (q.finiteFPDim_map k (I.obj V)).symm.trans
    (fpDim_of_inductionHomEquiv k F (I.obj V).1 V (fun X => e X V))

/-- The FP dimension of the relative center of F is the product of the
dimensions of its source and its target. -/
theorem globalFPDim_eq :
    letI := finiteTensorOfAdjunction k F adj
    globalFPDim k (RelativeCenter F) = globalFPDim k C * globalFPDim k D := by
  let := finiteTensorOfAdjunction k F adj
  let := forget_isTensorFunctor k F
  let q := IsTensorFunctor.toQuasiTensorStructure k (forget F)
  have h := fpDim_induction k F adj e (𝟙_ D)
  rw [q.rightAdjointDimension k (dominant_forget k F) adj, fpDim_unit, mul_one, mul_one] at h
  exact (div_eq_iff (QuasiTensorStructure.global_dimension_pos (D := D) k).ne').mp h

/-- EGNO 7.17.6, reduced to dominance of restriction and the representing
property of the induction end. Neither category is assumed semisimple. -/
theorem dimensionRatio_isIntegral (hdom : IsDominant (restrict F)) :
    IsIntegral ℤ (globalFPDim k D / globalFPDim k C) := by
  let := CentralEnd.finiteTensor k D
  let := finiteTensorOfAdjunction k F adj
  let := restrict_isTensorFunctor k F
  let q := IsTensorFunctor.toQuasiTensorStructure k (restrict F)
  have h := q.dimensionRatio_isIntegral k hdom
  rw [CentralEnd.globalFPDim_center k D, globalFPDim_eq k F adj e, pow_two,
    mul_div_mul_right _ _ (QuasiTensorStructure.global_dimension_pos (D := D) k).ne'] at h
  exact h

end CatLib.RelativeCenter
