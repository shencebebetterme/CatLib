/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:45:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualProjectors
public import CatLib.TensorCategory.Module.GeneratorCriteria
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-!
# Module category hypotheses for EGNO 7.16.7

Indecomposability and exactness imply finiteness over a finite multitensor
category. Over a tensor category every nonzero module category is faithful.
We record these facts so that the dimension theorem needs neither hypothesis
as additional data.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Finiteness
variable (k : Type*) [Field k] {C M : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

/-- Every simple class belongs to the finite set reachable from a fixed one.
In the empty case finiteness is automatic. -/
theorem IsIndecomposableModuleCategory.finiteAbelian_of_exact (h : IsExactModuleAction C M)
    (hi : IsIndecomposableModuleCategory k C M) : FiniteAbelianCategory k M := by
  let : Finite (SimpleClass M) := by
    cases isEmpty_or_nonempty (SimpleClass M) with
    | inl empty => infer_instance
    | inr nonempty =>
      obtain ⟨i⟩ := nonempty
      let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
      apply Set.finite_univ_iff.mp
      exact (LinearModuleCategory.finite_reachable (C := C) k i).subset
        (fun j _ => hi.reachable k h i j)
  exact finiteAbelian_of_exactModuleAction k h

end Finiteness

section Faithfulness
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [FiniteTensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [Nonempty (SimpleClass M)]

/-- A nonzero module over a tensor category is faithful in the sense of 7.12.9. -/
theorem isFaithfulModuleCategory_of_nonempty : IsFaithfulModuleCategory C M := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let i := Classical.arbitrary (SimpleClass M)
  intro U _ _
  exact ⟨i.rep, fun h => Simple.not_isZero U
    (actionRight_detects_zero (C := C) i.rep (Simple.not_isZero i.rep) U h)⟩

end Faithfulness

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Nonempty (SimpleClass M)]

/-- Finiteness of the module category can be inferred from the hypotheses of 7.16.7. -/
@[instance_reducible] def DualModuleCategory.finiteTensorOfIndecomposable
    (h : IsExactModuleAction C M) (hi : IsIndecomposableModuleCategory k C M) :
    FiniteTensorCategory k (DualModuleCategory C M k) := by
  let := hi.finiteAbelian_of_exact k h
  exact finiteTensorOfExact k h hi

end CatLib
