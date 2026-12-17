/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:53:18 +08:00
-/
import CatLib.TensorCategory.DominantEquivalence

/-! # EGNO 6.3.4 without semisimplicity or a specified adjoint -/

open CategoryTheory CatLib CatLib.FiniteTensorCategory

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Additive]

example (q : QuasiTensorStructure k F) (dom : IsDominant F) :
    globalFPDim k D ≤ globalFPDim k C ∧
      (globalFPDim k C = globalFPDim k D ↔ F.IsEquivalence) :=
  q.surjectiveDimension k dom

example [F.Monoidal] :
    IsTensorFunctor k F → IsDominant F →
      globalFPDim k D ≤ globalFPDim k C ∧
        (globalFPDim k C = globalFPDim k D ↔ F.IsEquivalence) := by
  intro h dom
  exact IsTensorFunctor.surjectiveDimension k F dom

#print axioms IsTensorFunctor.toQuasiTensorStructure
#print axioms FiniteTensorCategory.fpDim_eq_zero_iff
#print axioms FiniteTensorCategory.fpDim_shortExact
#print axioms FiniteTensorCategory.isIso_of_mono_of_fpDim_eq
#print axioms QuasiTensorStructure.finiteFPDim_map
#print axioms QuasiTensorStructure.surjectiveDimension
#print axioms IsTensorFunctor.surjectiveDimension
