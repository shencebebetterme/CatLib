/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:31:11 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.GroundLinearMaps
public import CatLib.TensorCategory.Tannaka.ExtendedFaithful

/-! # Descent of the linear exact fiber functor -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.GroundBasis

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open FieldExtension
set_option backward.isDefEq.respectTransparency false
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {C : Type*} [Category* C] [MonoidalCategory C]
    {F : C ⥤ ModuleCat.{u} K} [F.Monoidal] {z : TensorAut F} (D : GroundBasis k F z)

local notation "E" => FieldExtension.extension k K

attribute [local instance] FieldExtension.faithful FieldExtension.conservative
  FieldExtension.exact FieldExtension.linear

/-- The functor given by the ground-field coordinates. -/
def functor : C ⥤ ModuleCat.{u} k where
  obj := D.space
  map f := (D.lift_map f).choose
  map_id X := by
    apply (E).map_injective
    apply (cancel_mono (D.identify X).hom).mp
    rw [(D.lift_map _).choose_spec,F.map_id,(E).map_id,Category.id_comp,Category.comp_id]
  map_comp {X Y Z} f g := by
    apply (E).map_injective
    apply (cancel_mono (D.identify Z).hom).mp
    rw [(D.lift_map _).choose_spec,F.map_comp,(E).map_comp,Category.assoc,
      (D.lift_map _).choose_spec,reassoc_of% (D.lift_map f).choose_spec]

/-- Extending scalars recovers the original functor. -/
def comparison : D.functor ⋙ E ≅ F :=
  NatIso.ofComponents D.identify fun f => (D.lift_map f).choose_spec

instance faithful [F.Faithful] : D.functor.Faithful :=
  Functor.Faithful.of_comp_iso D.comparison

instance finite (X : C) : FiniteDimensional k (D.functor.obj X) :=
  Module.Finite.of_basis (D.coord X)

instance linear [Preadditive C] [Linear k C] [F.Linear k] : D.functor.Linear k where
  map_smul {X Y} f a := by
    apply (E).map_injective
    apply (cancel_mono (D.comparison.hom.app Y)).mp
    have h : (D.functor ⋙ E).Linear k := Functor.linear_of_iso k D.comparison.symm
    rw [(E).map_smul]
    exact congrArg (· ≫ D.comparison.hom.app Y) ((D.functor ⋙ E).map_smul a f)

instance preserves_limits [PreservesFiniteLimits F] : PreservesFiniteLimits D.functor := by
  have : PreservesFiniteLimits (D.functor ⋙ E) := preservesFiniteLimits_of_natIso D.comparison.symm
  exact preservesFiniteLimits_of_reflects_of_preserves D.functor E

instance preserves_colimits [PreservesFiniteColimits F] : PreservesFiniteColimits D.functor := by
  have : PreservesFiniteColimits (D.functor ⋙ E) :=
    preservesFiniteColimits_of_natIso D.comparison.symm
  exact preservesFiniteColimits_of_reflects_of_preserves D.functor E

end CatLib.Tannaka.GroundBasis
