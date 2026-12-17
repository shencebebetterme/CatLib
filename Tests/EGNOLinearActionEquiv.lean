/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:25:27 +08:00
-/
import CatLib.TensorCategory.Module.LinearActionEquiv

/-! EGNO 7.3.3, including both inverse laws and the exactness assertion in the footnote. -/

open CategoryTheory MonoidalCategory Limits CatLib

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [MonoidalCategory C] [RigidCategory C] [Abelian M] [Linear k M]

example (F : C ⥤ LeftExactEnd k M) [F.Monoidal] (X : C) :
    PreservesFiniteColimits (F.obj X).obj.unmop :=
  (LinearModuleStructure.obj_exact k C M F X).2

example (A B : LeftExactEnd k M) (m : M) :
    ((A ⊗ B).obj.unmop).obj m = A.obj.unmop.obj (B.obj.unmop.obj m) := rfl

variable [Abelian C] [Linear k C] [MonoidalPreadditive C] [IsMultitensorCategory k C]

example (F : C ⥤ LeftExactEnd k M) [F.Monoidal] [PreservesFiniteLimits F] (m : M) :
    PreservesFiniteColimits (F ⋙ LeftExactEnd.eval k M m) :=
  (LinearModuleStructure.eval_exact k C M F m).2

variable [LocallyFinite k M]

example (a : LinearModuleStructure k C M) :
    (linearModuleCategoryEquiv k C M).symm (linearModuleCategoryEquiv k C M a) = a :=
  (linearModuleCategoryEquiv k C M).left_inv a

example (F : C ⥤ LeftExactEnd k M) [m : F.Monoidal] [F.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    let G : LeftExactEnd.TensorFunctor k C M :=
      ⟨⟨F, m⟩, inferInstance, inferInstance, inferInstance⟩
    linearModuleCategoryEquiv k C M ((linearModuleCategoryEquiv k C M).symm G) = G :=
  (linearModuleCategoryEquiv k C M).right_inv _

#print axioms LeftExactEnd.forget_preservesFiniteLimits
#print axioms actionDualAdjunction_left_naturality
#print axioms actionRight_preservesEpimorphisms
#print axioms actionRight_preservesFiniteColimits
#print axioms LinearModuleStructure.obj_exact
#print axioms LinearModuleStructure.eval_exact
#print axioms LinearModuleStructure.linear_action
#print axioms linearModuleCategoryEquiv
