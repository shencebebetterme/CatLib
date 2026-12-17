/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:59:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactPairDominant
public import CatLib.TensorCategory.Module.DualLinearAction
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-! # The dual of an exact pair (EGNO 7.17.2–4)

The dual action is evaluation. Restriction of the acting category leaves
evaluation unchanged, so the dual pair is exact. To check exactness of the
dual tensor functor, we evaluate at a separator of the module category.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open DualModuleCategory
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w z

variable (k : Type*) [Field k] {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [IsTensorFunctor k F]
    (M : Type z) [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction D M] [LinearModuleCategory D M k]

omit [FiniteAbelianCategory k M] in
/-- Evaluation at a separator distinguishes maps in the dual category. -/
theorem DualModuleCategory.faithful_eval_of_separator (X : M) (sep : IsSeparator X) :
    (actionRight (DualModuleCategory D M k) X).Faithful where
  map_injective {Y _} f g h := ext_of_separator k X sep Y f g h

/-- Evaluation makes the original category a faithful module over its dual. -/
theorem DualModuleCategory.faithful_evaluation (exactD : IsExactModuleAction D M) :
    letI := finiteMultitensorOfExact k exactD
    IsFaithfulModuleCategory (DualModuleCategory D M k) M := by
  let := finiteMultitensorOfExact k exactD
  obtain ⟨X, _, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let := faithful_eval_of_separator (D := D) k M X sep
  intro U _ _
  refine ⟨X, fun z => Simple.not_isZero U ((IsZero.iff_id_eq_zero U).mpr ?_)⟩
  exact (actionRight (DualModuleCategory D M k) X).map_injective (z.eq_of_src _ _)

omit [F.Additive] [IsTensorFunctor k F] in
/-- Restriction does not change the value of a module endofunctor on `m`. -/
theorem dualTensorFunctor_exactPair (exactD : IsExactModuleAction D M) :
    letI := RestrictAction.action F M
    IsExactPair (dualTensorFunctor k F M) M := by
  let := RestrictAction.action F M
  intro P hp m
  exact DualModuleCategory.isExactModuleAction k exactD P hp m

/-- The dual functor is linear, faithful and exact with the strong monoidal
structure from restriction. This uses the finite multitensor structures
on the dual categories, including for decomposable modules. -/
theorem dualTensorFunctor_isTensorFunctor (exactD : IsExactModuleAction D M)
    (pair : IsExactPair F M) :
    letI := RestrictAction.action F M
    letI := RestrictAction.linearOfTensorFunctor F M k
    letI := finiteMultitensorOfExact k exactD
    letI := finiteMultitensorOfExact k (show IsExactModuleAction C M from pair)
    IsTensorFunctor k (dualTensorFunctor k F M) := by
  let := RestrictAction.action F M
  let := RestrictAction.linearOfTensorFunctor F M k
  let := finiteMultitensorOfExact k exactD
  let := finiteMultitensorOfExact k (show IsExactModuleAction C M from pair)
  obtain ⟨X, _, sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let := faithful_eval_of_separator (D := C) k M X sep
  obtain ⟨_, _⟩ := actionRight_exact k exactD X
  obtain ⟨_, _⟩ := actionRight_exact k (show IsExactModuleAction C M from pair) X
  refine { exactSeq := ?_ }
  intro S hs
  apply ShortExact.reflects_shortExact_of_faithful (actionRight (DualModuleCategory C M k) X)
  exact hs.map_of_exact (actionRight (DualModuleCategory D M k) X)

variable {F M} in
omit [F.Additive] [IsTensorFunctor k F] in
/-- A surjective exact pair has injective dual, in the language of 7.17.3. -/
theorem IsSurjectivePair.dual (exactD : IsExactModuleAction D M) (h : IsSurjectivePair F M) :
    letI := RestrictAction.action F M
    IsInjectivePair (dualTensorFunctor k F M) M :=
  ⟨dualTensorFunctor_exactPair k F M exactD, dualTensorFunctor_full_of_dominant M k F h.2⟩

/-- An injective exact pair has surjective dual. -/
theorem IsInjectivePair.dual [IsAlgClosed k] {A : Type u} {B : Type w}
    [Category.{v} A] [Category.{v} B] [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    {L : A ⥤ B} [L.Monoidal] [L.Additive] [IsTensorFunctor k L]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (exactB : IsExactModuleAction B N) (h : IsInjectivePair L N) :
    letI := RestrictAction.action L N
    IsSurjectivePair (dualTensorFunctor k L N) N := by
  let : L.Full := h.2
  exact ⟨dualTensorFunctor_exactPair k L N exactB, dualTensorFunctor_dominant_of_full k L N exactB h.1⟩

end CatLib
