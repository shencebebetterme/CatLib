/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:54:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictionMonoidal
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Exact pairs and dual tensor functors (EGNO 7.17.1–3)

Given an exact faithful module category over `D`, the extra condition on
`(F,M)` is projective exactness of the action restricted along `F : C ⥤ D`.
The dual functor keeps each endofunctor and each transformation, retaining
the lineator only at the objects of the form `F.obj X`.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (M : Type*) [Category* M] [MonoidalLeftAction D M]

/-- The additional condition of Definition 7.17.1, for a fixed action of `D`.
The ambient finiteness and faithfulness assumptions can be supplied separately. -/
def IsExactPair : Prop :=
  letI := RestrictAction.action F M
  IsExactModuleAction C M

theorem isExactPair_iff : IsExactPair F M ↔
    ∀ (P : C), Projective P → ∀ m : M, Projective (F.obj P ⊙ₗ m) := Iff.rfl

/-- Definition 7.17.3. Surjectivity means dominance, i.e. generation by subquotients. -/
def IsSurjectivePair : Prop := IsExactPair F M ∧ IsDominant F

/-- Definition 7.17.3. Tensor functors are already faithful, so injectivity
is the additional condition of fullness. -/
def IsInjectivePair : Prop := IsExactPair F M ∧ F.Full

variable (k : Type*) [Field k] [Abelian M] [Linear k M]

/-- Definition 7.17.2. Reversing the two tensor products puts composition
in the convention of the dual categories. -/
def dualTensorFunctor (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (M : Type*) [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction D M] :
    letI := RestrictAction.action F M
    DualModuleCategory D M k ⥤ DualModuleCategory C M k := by
  letI := RestrictAction.action F M
  exact reversedFunctor (RestrictAction.restrictionExact F M M k)

instance dualTensorFunctor_monoidal : (dualTensorFunctor k F M).Monoidal := by
  let := RestrictAction.action F M
  exact inferInstanceAs (reversedFunctor (RestrictAction.restrictionExact F M M k)).Monoidal

instance dualTensorFunctor_faithful : (dualTensorFunctor k F M).Faithful where
  map_injective h := by
    let := RestrictAction.action F M
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact congrArg (fun a => a.unmop.hom.hom) h

section Linear

variable [∀ X : D, (actionLeft M X).Additive]

instance dualTensorFunctor_additive : (dualTensorFunctor k F M).Additive where
  map_add := by
    let := RestrictAction.action F M
    intros
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    rfl

instance dualTensorFunctor_linear [∀ X : D, (actionLeft M X).Linear k] :
    (dualTensorFunctor k F M).Linear k where
  map_smul := by
    let := RestrictAction.action F M
    intros
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    rfl

end Linear

variable [Abelian C] [Linear k C] [Abelian D] [Linear k D]
    [LinearModuleCategory D M k] [F.Additive] [IsTensorFunctor k F]

/-- Restriction along an exact linear tensor functor preserves the two
linearity conditions and exactness in the acting argument. -/
theorem RestrictAction.linearOfTensorFunctor :
    letI := RestrictAction.action F M
    LinearModuleCategory C M k := by
  let := RestrictAction.action F M
  let : PreservesFiniteLimits F :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
      fun S h => ⟨(IsTensorFunctor.exactSeq (k := k) S h).exact,
        (IsTensorFunctor.exactSeq (k := k) S h).mono_f⟩
  let : PreservesFiniteColimits F :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr
      fun S h => ⟨(IsTensorFunctor.exactSeq (k := k) S h).exact,
        (IsTensorFunctor.exactSeq (k := k) S h).epi_g⟩
  exact {
    additive_left X := inferInstanceAs (actionLeft M (F.obj X)).Additive
    linear_left X := inferInstanceAs ((actionLeft M (F.obj X)).Linear k)
    linear_right m := inferInstanceAs ((F ⋙ actionRight D m).Linear k)
    leftExact_right m := inferInstanceAs (PreservesFiniteLimits (F ⋙ actionRight D m))
    rightExact_right m := inferInstanceAs (PreservesFiniteColimits (F ⋙ actionRight D m)) }

end CatLib
