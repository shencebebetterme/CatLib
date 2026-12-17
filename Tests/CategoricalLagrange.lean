/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:16:53 +08:00
-/
import CatLib.FusionCategory.Dimension.Lagrange

/-! # Lagrange's theorem for non-braided fusion categories -/

open CategoryTheory CatLib
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C D : Type*}
  [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]

example (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] [F.Full] [F.Faithful] :
    IsIntegral ℤ (fusionGlobalFPDim (C := D) k / fusionGlobalFPDim (C := C) k) :=
  categoricalLagrange k F (Functor.FullyFaithful.ofFullyFaithful F)

variable [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

example : ∃ X : Center C, fusionFPDim k X.1 = fusionGlobalFPDim (C := C) k / S.fpDim :=
  ⟨S.indexObject, S.fpDim_indexObject⟩

example (h : S ≠ ⊤) : 2 ≤ fusionGlobalFPDim (C := C) k / S.fpDim :=
  S.two_le_fpIndex h

example : IsIntegral ℤ (fusionGlobalFPDim (C := C) k / S.fpDim) := S.fpIndex_isIntegral

#print axioms fusionFPDim_isIntegral
#print axioms fpDim_regularHomObject
#print axioms regularHomWeight_gap
#print axioms ClosedSimpleClasses.fpIndex_eq_restrictionWeight
#print axioms ClosedSimpleClasses.fpDim_indexObject
#print axioms ClosedSimpleClasses.two_le_fpIndex
#print axioms ClosedSimpleClasses.fpIndex_isIntegral
#print axioms categoricalLagrange
