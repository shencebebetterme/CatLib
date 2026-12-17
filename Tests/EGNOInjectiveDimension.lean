/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:06:34 +08:00
-/
import CatLib.TensorCategory.InjectiveDimension
import books.Etingof_Tensor_Categories.Reading.FiniteTensorStatements

/-! # Both FP dimension criteria with the chapter's original hypotheses -/

open CategoryTheory CatLib books.Etingof_Tensor_Categories

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Additive] [F.Monoidal]

example : FiniteTensorStatements.injectiveDimension k F := by
  intro tensor full
  exact IsTensorFunctor.injectiveDimension k F

example : FiniteTensorStatements.surjectiveDimension k F := by
  intro tensor dominant
  exact IsTensorFunctor.surjectiveDimension k F dominant

#print axioms QuasiTensorStructure.simple_quotient_image
#print axioms QuasiTensorStructure.image_cover_epi
#print axioms QuasiTensorStructure.dominant_of_covers
#print axioms QuasiTensorStructure.dimension_bound_of_simple
#print axioms QuasiTensorStructure.injectiveDimension_of_simple
#print axioms IsTensorFunctor.injectiveDimension
