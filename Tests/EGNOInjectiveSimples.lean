/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:02:20 +08:00
-/
import CatLib.TensorCategory.InjectiveSimples

/-! The target in EGNO 6.3.1 need only be locally finite. -/

open CategoryTheory CatLib

example (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    IsTensorFunctor k F → F.Full → ∀ X : C, Simple X → Simple (F.obj X) := by
  intro _ _ X _
  exact IsTensorFunctor.simple_obj_of_full k F X

#check IsTensorFunctor.simple_obj_of_full
#print axioms IsTensorFunctor.simple_obj_of_full
