/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:58:59 +08:00
-/
module

public import CatLib.CategoryTheory.CStarSubcategory
public import CatLib.TensorCategory.Module.EvaluationFaithful
public import CatLib.TensorCategory.Unitary.ModuleEvaluation
public import CatLib.FusionCategory.Unitarity.ModuleFunctors
public import CatLib.FusionCategory.Unitarity.Linear.ModuleEquivalence
public import CatLib.TwoCategory.Modules.Semisimple
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion

/-! # Right exact module functors and their unitary presentation

The comparison is the identity on components and is strong monoidal for
endomorphisms. Transporting finite semisimplicity then supplies compatible
C*-norms on the equivariant transformations with their pointwise dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

section Exact
variable (C : Type*) {M N : Type*} [Category* C] [Category* M] [Category* N]
  [UnitaryFusionCategory C] [Abelian M] [Linear ℂ M] [Abelian N] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [LinearModuleCategory C M ℂ]
  [LinearModuleCategory C N ℂ] [CStarCategory M] [CStarCategory N]
  (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)

include sM in
/-- A strong unitary module functor out of a semisimple category is automatically
right exact and linear. -/
theorem unitary_le_rightExact :
    unitaryFunctor C M N ≤ rightExactModuleFunctor C M N ℂ :=
  fun F _ => F.rightExact_of_semisimple ℂ sM

variable [DaggerAction C M] [DaggerAction C N]
  [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N]

include sM sN in
theorem rightExact_inclusion_isEquivalence :
    (ObjectProperty.ιOfLE (unitary_le_rightExact C (N := N) sM)).IsEquivalence := by
  let := AdmitsFusion.ofExisting ℂ C
  let := IsUnitaryFusion.ofExisting C
  let := IsUnitaryModuleCategory.ofExisting C M sM
  let := IsUnitaryModuleCategory.ofExisting C N sN
  exact { essSurj := ⟨fun F => by
    obtain ⟨G,⟨i⟩,_,_,h⟩ := replace_functor F.obj
    exact ⟨⟨G,h⟩, ⟨ObjectProperty.isoMk _ i.symm⟩⟩⟩ }

/-- The comparison retains the underlying functors and the transformations. -/
def rightExactEquivalence :
    (unitaryFunctor C M N).FullSubcategory ≌ RightExactModuleFunctor C M N ℂ := by
  let := rightExact_inclusion_isEquivalence C sM sN
  exact (ObjectProperty.ιOfLE (unitary_le_rightExact C (N := N) sM)).asEquivalence

instance : (rightExactEquivalence C sM sN).functor.Linear ℂ where
  map_smul _ _ := rfl

instance : (rightExactEquivalence C sM sN).functor.Additive where
  map_add := by intros; rfl

instance : (rightExactEquivalence C sM sM).functor.Monoidal :=
  inferInstanceAs (ObjectProperty.ιOfLE (unitary_le_rightExact C (N := M) sM)).Monoidal

end Exact


section Metric

variable (C : Type*) {M : Type*} (N : Type*) [Category* C] [Category* M] [Category* N]
  [UnitaryFusionCategory C] [Abelian M] [Linear ℂ M] [Abelian N] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [LinearModuleCategory C M ℂ]
  [LinearModuleCategory C N ℂ] [CStarCategory M] [CStarCategory N]
  [DaggerAction C N] (sM : ∀ m : M, IsFiniteSemisimple m)

omit [DaggerAction C N] in
include sM in
/-- A separator detects all equivariant natural transformations. -/
theorem evaluate_faithful {P : M} (sep : IsSeparator P) :
    (evaluate C N P).Faithful := by
  let T := ObjectProperty.ιOfLE (unitary_le_rightExact C (N := N) sM)
  let V := RightExactModuleFunctor.evaluation ℂ C N P
  have : V.Faithful := RightExactModuleFunctor.faithful_evaluation ℂ N sep
  exact inferInstanceAs (T ⋙ V).Faithful

/-- Evaluation at a separator gives compatible C*-norms on all equivariant
transformations. The three Hom universes are independent. -/
@[instance_reducible] def evaluationCStar
    {P : M} (sep : IsSeparator P) :
    CStarCategory (unitaryFunctor C M N).FullSubcategory := by
  let E := evaluate C N P
  let : E.Faithful := evaluate_faithful C N sM sep
  let (X Y : (unitaryFunctor C M N).FullSubcategory) : FiniteDimensional ℂ (X ⟶ Y) :=
    FiniteDimensional.of_injective (E.mapLinearMap ℂ) E.map_injective
  exact CStarCategory.ofFaithful E (evaluate_dagger C N P)

/-- A finite semisimple source has a separator. No finiteness of the
number of simple objects of the target is needed. -/
@[instance_reducible] def functorCStar
    [FiniteAbelianCategory ℂ M] :
    CStarCategory (unitaryFunctor C M N).FullSubcategory :=
  evaluationCStar C N sM (FiniteAbelianCategory.exists_projective_separator (C := M) ℂ).choose_spec.2

end Metric


section Finite
universe v
variable (C : Type*) {M N : Type*} [Category.{v} C] [Category.{v} M] [Category.{v} N]
  [UnitaryFusionCategory C] [Abelian M] [Linear ℂ M] [Abelian N] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [LinearModuleCategory C M ℂ]
  [LinearModuleCategory C N ℂ] [CStarCategory M] [CStarCategory N]
  [DaggerAction C M] [DaggerAction C N] [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N]
  (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
local notation "U" => ObjectProperty.FullSubcategory (unitaryFunctor C M N)

@[instance_reducible] def functorAbelian : Abelian U := by
  let := RightExactModuleFunctor.abelian ℂ C M N
  let E := rightExactEquivalence C sM sN
  let : HasFiniteProducts U := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  exact abelianOfEquivalence E.functor

/-- Finite semisimplicity of the unitary module functor category.
The two module categories can be decomposable. -/
theorem functor_finite_semisimple :
    letI := functorAbelian C sM sN
    FiniteAbelianCategory ℂ U ∧ ∀ F : U, IsFiniteSemisimple F := by
  let := functorAbelian C sM sN
  let := RightExactModuleFunctor.abelian ℂ C M N
  let := RightExactModuleFunctor.finiteAbelian ℂ C M N
  let E := rightExactEquivalence C sM sN
  exact ⟨FiniteAbelianCategory.ofLinearEquivalence ℂ E, isFiniteSemisimple_of_equivalence E
    (RightExactModuleFunctor.semisimple_of_multifusion (C := C) ℂ sM sN)⟩

end Finite

end CatLib.Unitary.Modules
