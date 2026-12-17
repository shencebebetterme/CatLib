/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:27:50 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.BilinearTransformations
public import Mathlib.CategoryTheory.Monoidal.Multifunctor
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Extending tensor comparisons from simple objects

In a split semisimple source category, natural comparisons
F(X) ⊗ F(Y) ≅ F(X ⊗ Y) can be specified on pairs of simple representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory CategoryTheory.MonoidalCategory
section Instances
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (k : Type*) [Field k] [Linear k C] [Linear k D]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
instance tensorPreAdditive : (curriedTensorPre F).Additive where
  map_add := by intros; ext; simp

omit [MonoidalCategory D] [MonoidalPreadditive D] in
instance tensorPostAdditive : (curriedTensorPost F).Additive where
  map_add := by intros; ext; simp

include k in
omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [F.Additive] in
instance tensorPreLinear : (curriedTensorPre F).Linear k where
  map_smul := by intros; ext; simp

include k in
omit [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Additive] in
instance tensorPostLinear : (curriedTensorPost F).Linear k where
  map_smul := by intros; ext; simp

end Instances

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (k : Type*) [Field k] [Linear k C] [Linear k D]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- A natural isomorphism F(X) ⊗ F(Y) ≅ F(X ⊗ Y) extending prescribed
comparisons on the simple objects of a split semisimple category. -/
def tensorComparison (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X)
    (v : ∀ (i j : SimpleClass C), F.obj i.rep ⊗ F.obj j.rep ≅ F.obj (i.rep ⊗ j.rep)) :
    curriedTensorPre F ≅ curriedTensorPost F := by
  let (X : C) : ((curriedTensorPre F).obj X).Additive := inferInstanceAs (F ⋙ tensorLeft (F.obj X)).Additive
  let (X : C) : ((curriedTensorPost F).obj X).Additive := inferInstanceAs ((tensorLeft X) ⋙ F).Additive
  let (X : C) : ((curriedTensorPre F).obj X).Linear k := inferInstanceAs ((F ⋙ tensorLeft (F.obj X)).Linear k)
  let (X : C) : ((curriedTensorPost F).obj X).Linear k := inferInstanceAs (((tensorLeft X) ⋙ F).Linear k)
  exact bilinearIso k split ss split ss (curriedTensorPre F) (curriedTensorPost F) v

end CatLib.Semisimple
