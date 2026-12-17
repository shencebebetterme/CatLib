/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:08:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SubquotientImageFinite
public import CatLib.TensorCategory.ImageFactorization
public import CatLib.TensorCategory.ImageDimension

/-! # Frobenius–Perron dimension of the canonical tensor image (EGNO 6.3.5)

The intermediate category is the full subcategory of subquotients of
functor values. In a finite target, ambient projectives have universal
quotients in this subcategory, so the image is itself finite. The two
dimension criteria now follow from the dominant–full factorization.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits FiniteTensorCategory subquotientImage
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [h : IsTensorFunctor k F]

/-- The canonical image of a tensor functor between finite tensor categories
is finite, with tensor operations inherited from the target. -/
@[instance_reducible] def subquotientImage.finiteTensorCategory :
    FiniteTensorCategory k (subquotientImage F).FullSubcategory := by
  letI := subquotientImage.tensorCategory k F
  have := F.preservesEpimorphisms_of_preserves_shortExact_right
    (fun S hs => ⟨(h.exactSeq S hs).exact, (h.exactSeq S hs).epi_g⟩)
  letI := subquotientImage.finiteAbelian k F
  exact FiniteTensorCategory.ofExisting k _

namespace IsTensorFunctor
variable [IsAlgClosed k]

/-- EGNO 6.3.5. Equality of the dimension of the actual image with that
of the source characterizes fullness, and equality with that of the
target characterizes dominance. Tensor functors here are already faithful. -/
theorem canonicalImageDimension :
    letI := subquotientImage.finiteTensorCategory k F
    (globalFPDim k (subquotientImage F).FullSubcategory = globalFPDim k C ↔ F.Full) ∧
    (globalFPDim k (subquotientImage F).FullSubcategory = globalFPDim k D ↔ IsDominant F) := by
  let := subquotientImage.isMonoidal k F
  let := subquotientImage.finiteTensorCategory k F
  let := isTensorFunctor_inclusion k F
  let := isTensorFunctor_corestrict k F
  exact imageDimension k (corestrict F) (subquotientImage F).ι
    (dominant_corestrict F) (factorization F)

include k in
/-- The two equivalence criteria for the canonical factors immediately
preceding EGNO 6.3.5. -/
theorem canonicalFactors_isEquivalence :
    ((corestrict F).IsEquivalence ↔ F.Full) ∧
    ((subquotientImage F).ι.IsEquivalence ↔ IsDominant F) := by
  let := subquotientImage.isMonoidal k F
  let := subquotientImage.finiteTensorCategory k F
  let := isTensorFunctor_inclusion k F
  let := isTensorFunctor_corestrict k F
  have dims := canonicalImageDimension k F
  have src := surjectiveDimension k (corestrict F) (dominant_corestrict F)
  have tgt := injectiveDimension k (subquotientImage F).ι
  exact ⟨src.2.symm.trans (eq_comm.trans dims.1), tgt.2.symm.trans dims.2⟩

end IsTensorFunctor
end CatLib
