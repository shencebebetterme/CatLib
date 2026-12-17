/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:15:03 +08:00
-/
import CatLib.TensorCategory.ImageDimension

/-! # EGNO 6.3.5–6 for arbitrary finite tensor categories -/

open CategoryTheory CatLib CatLib.FiniteTensorCategory

variable (k : Type*) [Field k] [IsAlgClosed k] {C E D : Type*}
    [Category* C] [Category* E] [Category* D] [FiniteTensorCategory k C]
    [FiniteTensorCategory k E] [FiniteTensorCategory k D]
    (F : C ⥤ E) (G : E ⥤ D) [F.Additive] [F.Monoidal] [G.Additive] [G.Monoidal]
    [IsTensorFunctor k F] [IsTensorFunctor k G] {H : C ⥤ D}

example [G.Full] (e : F ⋙ G ≅ H) (image : subquotientImage H = G.essImage) :
    (globalFPDim k E = globalFPDim k C ↔ H.Full) ∧
    (globalFPDim k E = globalFPDim k D ↔ IsDominant H) :=
  IsTensorFunctor.subquotientImageDimension k F G e image

-- There is no dominance or fullness assumption on either factor here.
example (hC : globalFPDim k E < globalFPDim k C) (hD : globalFPDim k E < globalFPDim k D) :
    ¬ (F ⋙ G).Full ∧ ¬ IsDominant (F ⋙ G) :=
  IsTensorFunctor.not_full_not_dominant k F G (Iso.refl _) (lt_min hC hD)

#print axioms IsDominant.of_comp_iso
#print axioms IsDominant.comp_equivalence_iso
#print axioms IsTensorFunctor.dominant_iff_image
#print axioms IsTensorFunctor.imageDimension
#print axioms IsTensorFunctor.subquotientImageDimension
#print axioms IsTensorFunctor.not_full_not_dominant
