/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:07:56 +08:00
-/
import CatLib.TensorCategory.Center.RelativeDominance

open CategoryTheory CatLib FiniteTensorCategory

variable (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D]
    [FiniteTensorCategory k D] {P : ObjectProperty D} (h : IsTensorSubcategory P)

-- No supplied adjoint, relative-center dimension or dominance witness.
example :
    letI := h.finiteTensorCategory k
    IsIntegral ℤ (globalFPDim k D / globalFPDim k P.FullSubcategory) :=
  h.index_isIntegral k

example :
    letI := h.isMonoidal
    IsDominant (RelativeCenter.restrict P.ι) := RelativeEnd.dominant_restrict k h

noncomputable example :
    letI := h.isMonoidal
    Σ I : D ⥤ RelativeCenter P.ι, RelativeCenter.forget P.ι ⊣ I :=
  RelativeEnd.finiteAdjunction k h

#print axioms RelativeEnd.finiteAdjunction
#print axioms RelativeEnd.inductionHomEquiv
#print axioms RelativeEnd.epi_comparison
#print axioms RelativeEnd.dominant_restrict
#print axioms IsTensorSubcategory.index_isIntegral
