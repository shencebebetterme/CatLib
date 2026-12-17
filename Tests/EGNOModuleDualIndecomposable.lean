/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:57:59 +08:00
-/
import CatLib.TensorCategory.Module.DualIndecomposable

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib
open scoped MonoidalLeftAction

#check DualModuleCategory.exists_rankOne_epi
#check DualModuleCategory.exists_translate_epi_of_nonzero
#check DualModuleCategory.indecomposable
#print axioms DualModuleCategory.exists_rankOne_epi
#print axioms DualModuleCategory.exists_translate_epi_of_nonzero
#print axioms DualModuleCategory.indecomposable

universe u v w

example (k : Type*) [Field k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (h : IsExactModuleAction C M) :
    letI := DualModuleCategory.finiteMultitensorOfExact k h
    LinearModuleCategory (DualModuleCategory C M k) M k ∧
    IsExactModuleAction (DualModuleCategory C M k) M ∧
    IsIndecomposableModuleCategory k (DualModuleCategory C M k) M :=
  ⟨DualModuleCategory.linearModuleCategory k h, DualModuleCategory.isExactModuleAction k h,
    DualModuleCategory.indecomposable k h⟩
