/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:59:13 +08:00
-/
import CatLib.TensorCategory.Module.DualProjectors

open CatLib CategoryTheory MonoidalCategory Limits
open scoped Classical
open CatLib.DualModuleCategory

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (h : IsExactModuleAction C M)

include h in
example (j : ActionOrbit k h) :
    letI := finiteMultitensorOfExact k h
    ∃ V : DualModuleCategory C M k, Simple V := by
  let := finiteMultitensorOfExact k h
  obtain ⟨V, _, hs, _⟩ := unit_projectors k h
  exact ⟨V j, hs j⟩

noncomputable example [Nonempty (SimpleClass M)] (hi : IsIndecomposableModuleCategory k C M) :
    FiniteTensorCategory k (DualModuleCategory C M k) :=
  finiteTensorOfExact k h hi

#print axioms MultiringCategory.coordinate_unique
#print axioms MultiringCategory.simple_coordinate
#print axioms MultiringCategory.exists_simple_projectors
#print axioms DualModuleCategory.unit_projectors
#print axioms DualModuleCategory.unit_scalars_of_indecomposable
#print axioms DualModuleCategory.finiteTensorOfExact
