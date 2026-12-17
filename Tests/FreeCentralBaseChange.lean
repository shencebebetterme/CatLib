/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:22:02 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.FreeBaseChange

/-! # Naturality on free modules under change of central algebra -/

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib
open scoped CatLib.CentralMonObj

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {A : Mon C} {B : Mon D}
    [CentralMonObj A.X] [CentralMonObj B.X] (e : CentralMonObj.BaseChange F A B)

example (X : C) :
    (rightModuleMonad B.X).η.app (F.obj X) ≫ (e.freeIso X).hom.f =
      F.map ((rightModuleMonad A.X).η.app X) := e.generator_freeIso X

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [PreservesColimitsOfShape WalkingParallelPair F]

example : ∃ α : F ⋙ (rightModuleMonad B.X).free ≅ (rightModuleMonad A.X).free ⋙ e.functor,
    α.hom.IsMonoidal := ⟨e.freeComparison, inferInstance⟩

#print axioms CentralMonObj.BaseChange.freeComparison
#print axioms CentralMonObj.BaseChange.generator_freeIso
#print axioms CentralMonObj.generator_free_δ
#print axioms CentralMonObj.generator_free_μ
#print axioms CentralMonObj.BaseChange.freeComparison_monoidal
