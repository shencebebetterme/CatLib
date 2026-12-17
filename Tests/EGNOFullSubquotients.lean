/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:13:18 +08:00
-/
import CatLib.TensorCategory.FullSubquotients

open CategoryTheory CatLib

example (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [F.Full] :
    subquotientImage F = F.essImage := by
  funext Y
  exact propext (IsTensorFunctor.subquotientImage_iff k F Y)

#check IsTensorFunctor.essImage_of_mono
#check IsTensorFunctor.essImage_of_epi
#check IsTensorFunctor.subquotientImage_iff
#print axioms IsTensorFunctor.subquotientImage_iff
