/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:09:30 +08:00
-/
import CatLib.TensorCategory.CanonicalImageDimension

open CategoryTheory CatLib CatLib.FiniteTensorCategory

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [IsTensorFunctor k F]

noncomputable example : FiniteTensorCategory k (subquotientImage F).FullSubcategory :=
  subquotientImage.finiteTensorCategory k F

example [IsAlgClosed k] :
    letI := subquotientImage.finiteTensorCategory k F
    (globalFPDim k (subquotientImage F).FullSubcategory = globalFPDim k C ↔ F.Full) ∧
    (globalFPDim k (subquotientImage F).FullSubcategory = globalFPDim k D ↔ IsDominant F) :=
  IsTensorFunctor.canonicalImageDimension k F

include k in
example [IsAlgClosed k] :
    ((subquotientImage.corestrict F).IsEquivalence ↔ F.Full) ∧
    ((subquotientImage F).ι.IsEquivalence ↔ IsDominant F) :=
  IsTensorFunctor.canonicalFactors_isEquivalence k F

#print axioms CatLib.subquotientImage.isTensorSubcategory
#print axioms CatLib.subquotientImage.tensorCategory
#print axioms CatLib.subquotientImage.dominant_corestrict
#print axioms CatLib.subquotientImage.isTensorFunctor_inclusion
#print axioms CatLib.subquotientImage.isTensorFunctor_corestrict
#print axioms CatLib.subquotientImage.finiteTensorCategory
#print axioms CatLib.IsTensorFunctor.canonicalImageDimension
#print axioms CatLib.IsTensorFunctor.canonicalFactors_isEquivalence
