/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:01:03 +08:00
-/
import CatLib.TensorCategory.IntegralFiber.Basic

/-! EGNO 6.1.14, including (6.4) on arbitrary objects. -/
noncomputable section
open CategoryTheory MonoidalCategory CatLib

universe w u
variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{w} C]
    [FiniteTensorCategory k C] (P : SimpleProjectiveCovers C) (h : P.IsIntegral k)

example : P.IsIntegral k ↔ ∃ F : C ⥤ ModuleCat.{w} k, Nonempty (QuasiFiberStructure k F) :=
  P.isIntegral_iff_exists_quasiFiber k

include h in
example : ∃ F : C ⥤ ModuleCat.{w} k, Nonempty (QuasiFiberStructure k F) :=
  P.exists_quasiFiber k h

variable [Finite (SimpleClass C)]

example (X : C) : (Module.finrank k ((P.integralFiber k h).obj X) : ℝ) = P.fpDim k X :=
  P.integralFiber_finrank k h X

example : IsFiberFunctorBase k (P.integralFiber k h) := P.integralFiberBase k h

example : QuasiFiberStructure k (P.integralFiber k h) := P.integralQuasiFiber k h

#print axioms CatLib.SimpleProjectiveCovers.coverVector_independent
#print axioms CatLib.SimpleProjectiveCovers.coverBasis
#print axioms CatLib.SimpleProjectiveCovers.integralFiber_finrank
#print axioms CatLib.SimpleProjectiveCovers.integralFiber_finrank_unit
#print axioms CatLib.SimpleProjectiveCovers.integralFiberUnitIso
#print axioms CatLib.SimpleProjectiveCovers.integralFiber_finrank_pair
#print axioms CatLib.SimpleProjectiveCovers.integralPairBasis
#print axioms CatLib.SimpleProjectiveCovers.integralFiberBase
#print axioms CatLib.SimpleProjectiveCovers.integralRegularObject_isSeparator
#print axioms CatLib.SimpleProjectiveCovers.liftTensorBasis_coverBasis
#print axioms CatLib.SimpleProjectiveCovers.integralComparisonMap
#print axioms CatLib.SimpleProjectiveCovers.integralQuasiFiber
#print axioms CatLib.SimpleProjectiveCovers.integralQuasiFiber_apply
#print axioms CatLib.SimpleProjectiveCovers.exists_quasiFiber
#print axioms CatLib.SimpleProjectiveCovers.isIntegral_iff_exists_quasiFiber
