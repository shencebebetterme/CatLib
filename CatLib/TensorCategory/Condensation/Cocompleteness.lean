/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:36:01 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.TensorRightExact
public import CatLib.CategoryTheory.Abelian.MonadAlgebras
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import CatLib.TensorCategory.Module.ModuleSemisimplicity
public import CatLib.TensorCategory.Condensation.LocalBraiding

/-! # Cocompleteness and closed structure after extending scalars

The free module on a separator separates modules. Relative tensor
preserves colimits by its coequalizer presentation, hence has a right
adjoint by the special adjoint functor theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory BraidedCategory Limits
set_option backward.isDefEq.respectTransparency false

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalClosed C] [Abelian C] [MonoidalPreadditive C]
    [HasColimits C] [HasSeparator C]
    (A : C) [MonObj A] [IsCommMonObj A] [(IsLocalModule A).ι.IsEquivalence]

omit [Abelian C] [MonoidalPreadditive C] [HasColimits C] [HasSeparator C]
    [IsCommMonObj A] [(IsLocalModule A).ι.IsEquivalence] in
local instance monadPreserves : PreservesColimits ((rightModuleMonad A) : C ⥤ C) :=
  inferInstanceAs (PreservesColimits (tensorRight A))

omit [Abelian C] [MonoidalPreadditive C] [HasSeparator C] [IsCommMonObj A] in
theorem hasColimits : HasColimits (LocalModules A) := by
  have : HasColimits (RightModules A) :=
    hasColimits_of_hasColimits_createsColimits (rightModuleMonad A).forget
  exact hasColimits_of_hasColimits_createsColimits (IsLocalModule A).ι

omit [MonoidalClosed C] [Abelian C] [MonoidalPreadditive C] [HasColimits C]
    [IsCommMonObj A] in
theorem hasSeparator : HasSeparator (LocalModules A) := by
  have : HasSeparator (RightModules A) := HasSeparator.of_adjunction (rightModuleMonad A).adj
  exact HasSeparator.of_adjunction (IsLocalModule A).ι.asEquivalence.symm.toAdjunction

omit [Abelian C] [MonoidalPreadditive C] [HasSeparator C] [IsCommMonObj A] in
/-- Free modules on compact objects are compact in the category of modules. -/
theorem finitelyPresentable_of_free (X : C) [IsFinitelyPresentable.{0} X]
    (M : LocalModules A) (e : (rightModuleMonad A).free.obj X ≅ M.obj) :
    IsFinitelyPresentable.{0} M := by
  have : HasColimits (RightModules A) :=
    hasColimits_of_hasColimits_createsColimits (rightModuleMonad A).forget
  have : HasColimits (LocalModules A) := hasColimits A
  let t := (IsLocalModule A).ι.asEquivalence
  let := Cardinal.fact_isRegular_aleph0.{0}
  have : PreservesColimits (t.functor ⋙ (rightModuleMonad A).forget) := inferInstance
  have : PreservesColimitsOfSize.{0,0} (t.functor ⋙ (rightModuleMonad A).forget) :=
    preservesColimitsOfSize_shrink _
  let adj := (rightModuleMonad A).adj.comp t.symm.toAdjunction
  have : (t.symm.inverse ⋙ (rightModuleMonad A).forget).IsCardinalAccessible Cardinal.aleph0.{0} := by
    change (t.functor ⋙ (rightModuleMonad A).forget).IsFinitelyAccessible.{0}
    rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
    infer_instance
  have : IsCardinalPresentable (t.inverse.obj ((rightModuleMonad A).free.obj X))
      Cardinal.aleph0.{0} := adj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{0} X
  exact isCardinalPresentable_of_iso
    (t.inverse.mapIso e ≪≫ (t.unitIso.app M).symm) Cardinal.aleph0.{0}

@[instance_reducible] def abelian : Abelian (LocalModules A) := by
  have : HasColimits (LocalModules A) := hasColimits A
  have : HasFiniteLimits (LocalModules A) :=
    hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits (IsLocalModule A).ι
  exact abelianOfConservativeFunctor (IsLocalModule A).ι

omit [MonoidalPreadditive C] [HasSeparator C] in
theorem preserves_tensorRight (M : LocalModules A) :
    PreservesColimits (tensorRight M) := by
  have : HasColimits (LocalModules A) := hasColimits A
  have : HasColimits (RightModules A) :=
    hasColimits_of_hasColimits_createsColimits (rightModuleMonad A).forget
  constructor
  intro J _
  have : PreservesColimitsOfShape J (tensorRight M ⋙ forget A) :=
    RightModules.preservesColimitsOfShape_tensorRight (IsLocalModule A).ι M.obj J
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget A)

/-- Internal hom of modules, constructed by the special adjoint functor theorem. -/
@[instance_reducible] def closed : MonoidalClosed (LocalModules A) where
  closed M := by
    have : HasColimits (LocalModules A) := hasColimits A
    have : HasSeparator (LocalModules A) := hasSeparator A
    let := abelian A
    have := preserves_tensorRight A M
    have : PreservesColimits (tensorLeft M) :=
      preservesColimits_of_natIso (tensorLeftIsoTensorRight M).symm
    have := isLeftAdjoint_of_preservesColimits_of_isSeparating.{v}
      (isSeparator_separator (LocalModules A)) (tensorLeft M)
    exact ⟨(tensorLeft M).rightAdjoint, Adjunction.ofIsLeftAdjoint _⟩

end CatLib.LocalModules
