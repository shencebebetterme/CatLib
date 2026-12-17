/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:01:08 +08:00
-/
import CatLib.TensorCategory.Center.RelativeDimension

/-! EGNO 7.17.6. Both categories may have independent object and morphism universes. -/

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.FiniteTensorCategory

universe u v w x y
variable (k : Type u) [Field k] {C : Type v} {D : Type w}
    [Category.{x} C] [Category.{y} D] [FiniteTensorCategory k C]
    [FiniteTensorCategory k D] (F : C ⥤ D) [F.Monoidal]

example : Abelian (RelativeCenter F) := inferInstance
example : PreservesFiniteLimits (RelativeCenter.forget F) := inferInstance
example : PreservesFiniteColimits (RelativeCenter.restrict F) := inferInstance
example : IsTensorFunctor k (RelativeCenter.forget F) :=
  RelativeCenter.forget_isTensorFunctor k F
example : IsTensorFunctor k (RelativeCenter.restrict F) :=
  RelativeCenter.restrict_isTensorFunctor k F

variable {I : D ⥤ RelativeCenter F} (adj : RelativeCenter.forget F ⊣ I)
include adj

example : FiniteTensorCategory k (RelativeCenter F) :=
  RelativeCenter.finiteTensorOfAdjunction k F adj

variable [IsAlgClosed k] [F.Additive] [IsTensorFunctor k F]
    (e : ∀ X V : D, (X ⟶ (I.obj V).1) ≃ₗ[k] (F ⋙ tensorLeft X ⟶ F ⋙ tensorRight V))
include e

example (V : D) :
    letI := RelativeCenter.finiteTensorOfAdjunction k F adj
    fpDim k (I.obj V) = globalFPDim k C * fpDim k V :=
  RelativeCenter.fpDim_induction k F adj e V

example :
    letI := RelativeCenter.finiteTensorOfAdjunction k F adj
    globalFPDim k (RelativeCenter F) = globalFPDim k C * globalFPDim k D :=
  RelativeCenter.globalFPDim_eq k F adj e

example (h : IsDominant (RelativeCenter.restrict F)) :
    IsIntegral ℤ (globalFPDim k D / globalFPDim k C) :=
  RelativeCenter.dimensionRatio_isIntegral k F adj e h

#print axioms CatLib.RelativeCenter.relativeLimitConeIsLimit
#print axioms CatLib.RelativeCenter.relativeColimitCoconeIsColimit
#print axioms CatLib.RelativeCenter.forget_isTensorFunctor
#print axioms CatLib.RelativeCenter.restrict_isTensorFunctor
#print axioms CatLib.RelativeCenter.dominant_forget
#print axioms CatLib.RelativeCenter.finiteAbelianOfAdjunction
#print axioms CatLib.RelativeCenter.finiteTensorOfAdjunction
#print axioms CatLib.RelativeCenter.finrank_hom_induction
#print axioms CatLib.RelativeCenter.fpDim_of_inductionHomEquiv
#print axioms CatLib.RelativeCenter.fpDim_induction
#print axioms CatLib.RelativeCenter.globalFPDim_eq
#print axioms CatLib.RelativeCenter.dimensionRatio_isIntegral
