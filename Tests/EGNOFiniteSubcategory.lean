/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:04:17 +08:00
-/
import CatLib.TensorCategory.FiniteSubcategory
import CatLib.TensorCategory.Center.RelativeDimension

/-! Regression tests for the full inclusion in EGNO 7.17.6. -/

open CategoryTheory MonoidalCategory Limits CatLib CatLib.FiniteTensorCategory
noncomputable section

variable (k : Type*) [Field k] {D : Type*} [Category* D] [FiniteTensorCategory k D]
    (P : ObjectProperty D) (h : IsTensorSubcategory P)

include h

example :
    letI := h.isMonoidal
    letI := h.finiteTensorCategory k
    IsTensorFunctor k P.ι ∧ PreservesFiniteLimits P.ι ∧ PreservesFiniteColimits P.ι := by
  let := h.isMonoidal
  let := h.finiteTensorCategory k
  exact ⟨h.isTensorFunctor_inclusion k, h.preservesFiniteLimits_ι, h.preservesFiniteColimits_ι⟩

example :
    letI := h.isMonoidal
    letI := h.finiteTensorCategory k
    ∀ X Y : P.FullSubcategory, P.ι.obj (X ⊗ Y) = X.obj ⊗ Y.obj := by
  intro X Y
  rfl

example [IsAlgClosed k] :
    letI := h.isMonoidal
    letI := h.finiteTensorCategory k
    ∀ (I : D ⥤ RelativeCenter P.ι) (_ : RelativeCenter.forget P.ι ⊣ I),
      (∀ X V : D, (X ⟶ (I.obj V).1) ≃ₗ[k] (P.ι ⋙ tensorLeft X ⟶ P.ι ⋙ tensorRight V)) →
      IsDominant (RelativeCenter.restrict P.ι) →
      IsIntegral ℤ (globalFPDim k D / globalFPDim k P.FullSubcategory) := by
  let := h.isMonoidal
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  exact fun _ adj e dom => RelativeCenter.dimensionRatio_isIntegral k P.ι adj e dom

#print axioms CatLib.FiniteAbelianCategory.ofClosedUnderSubquotients
#print axioms CatLib.IsTensorSubcategory.isMonoidal
#print axioms CatLib.IsTensorSubcategory.abelian
#print axioms CatLib.IsTensorSubcategory.preservesFiniteLimits_ι
#print axioms CatLib.IsTensorSubcategory.preservesFiniteColimits_ι
#print axioms CatLib.IsTensorSubcategory.finiteTensorCategory
#print axioms CatLib.IsTensorSubcategory.isTensorFunctor_inclusion
