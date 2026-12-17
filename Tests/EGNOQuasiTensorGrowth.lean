/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:31:36 +08:00
-/
import CatLib.TensorCategory.Growth

open CatLib CategoryTheory Limits

example {k C D : Type*} [Field k] [IsAlgClosed k] [Category* C] [Category* D]
    [Abelian C] [Linear k C] [MonoidalCategory C] [FiniteTensorCategory k D]
    {F : C ⥤ D} [F.Additive] (q : QuasiTensorStructure k F) : HasSubexponentialGrowth C :=
  q.subexponentialGrowth k

#print axioms FiniteTensorCategory.one_le_fpDim_of_nonzero
#print axioms QuasiTensorStructure.length_tensorPower_le
#print axioms QuasiTensorStructure.subexponentialGrowth
