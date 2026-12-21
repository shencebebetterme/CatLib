/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:05:39 +08:00
-/
module

public import CatLib.TensorCategory.Resize
public import CatLib.TensorCategory.RelativeSequence.TranslationTransport
public import CatLib.TensorCategory.Module.RankOneEvaluation

/-! # Small morphism spaces for exact module categories

In a category of module functors, evaluation on a separator detects
transformations. This allows a model in the Hom universe of the target,
without lowering the universe of objects in either input.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
universe v u

variable {k : Type*} [Field k]

theorem LinearAction.resize {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] {R : Type u} [Category* R] [Abelian R] [Linear k R]
    [MonoidalLeftAction C R] [LinearModuleCategory C R k] [FiniteAbelianCategory k R]
    [LocallySmall.{v} R] (ex : IsExactModuleAction C R) :
    ∃ (U : Type u) (_ : Category.{v} U) (_ : Abelian U) (_ : Linear k U)
      (_ : MonoidalLeftAction C U) (_ : LinearModuleCategory C U k)
      (_ : FiniteAbelianCategory k U) (_ : IsExactModuleAction C U)
      (e : ModuleEquivalence C U R), e.toFunctor.Linear k := by
  let e := (ShrinkHoms.equivalence.{v} R).symm
  let := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  let := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  let := linearOfFullyFaithful k e.functor e.fullyFaithfulFunctor
  let := linearFunctor_ofFullyFaithful k e.functor e.fullyFaithfulFunctor
  let : HasFiniteProducts (ShrinkHoms R) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let := abelianOfEquivalence e.functor
  let := FiniteAbelianCategory.ofLinearEquivalence k e
  let := along C e
  let := linearAlong C e k
  let a : ModuleEquivalence C (ShrinkHoms R) R :=
    { toFunctor := e.functor, linear := alongLinear C e }
  refine ⟨_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,?_,a,inferInstanceAs (e.functor.Linear k)⟩
  intro p hp x
  exact (e.map_projective_iff _).mp (Projective.of_iso (alongIso C e p x).symm (ex p hp _))

theorem RightExactModuleFunctor.locallySmall_of_separator
    {C M P : Type*} [Category.{v} C] [Category.{v} M] [Category.{v} P]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [Abelian P] [Linear k P]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C P] :
    LocallySmall.{v} (RightExactModuleFunctor C M P k) := by
  obtain ⟨m,_,s⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  let := faithful_evaluation k P (A := C) s
  exact locallySmall_of_faithful (evaluation k C P m)

end CatLib
