/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:42:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemInduction
public import CatLib.FusionCategory.Grading.CrossedSystemRealization
public import CatLib.FusionCategory.Grading.GradedTensorMaps

/-! # Graded tensor functors defined on neutral objects and lines -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C]
  [FusionCategory k D] [Fintype (SimpleClass D)]
  (S : LinearData k G C) (γ : FusionGrading k D G)
set_option backward.isDefEq.respectTransparency false

def presentation : S.homogeneous.grading.Presentation S.Part where
  generators := S.homogeneous.singletons
  degree := S.degree
  member := S.homogeneous.component
  cover X := S.homogeneous.exists_singleton _ X.property

/-- A neutral functor and invertible images of the lines in the prescribed
degrees. The two families of isomorphisms are evaluated in the target. -/
structure Mapping where
  base : C ⥤ D
  [additive : base.Additive]
  [linear : base.Linear k]
  [monoidal : base.Monoidal]
  neutral (X : C) : γ.component k D 1 (base.obj X)
  image : S.data.Image base
  graded (g : G) : γ.component k D g (image.line g)

namespace Mapping
attribute [instance] additive linear monoidal

variable {S γ} (T : S.Mapping γ)

def onPairs : S.presentation.Maps γ where
  functor := T.image.assembly
  preserves X := by
    obtain ⟨g,Y⟩ := X
    simpa only [one_mul] using! γ.tensor_support (T.neutral Y) (T.graded g)

/-- The induced graded tensor functor, including finite sums of pairs. -/
def induce : S.homogeneous.grading.GradedMaps γ :=
  S.presentation.extendMap T.onPairs

/-- Restriction to singleton matrices agrees monoidally with the formula on pairs. -/
def restriction : S.homogeneous.inclusion ⋙ T.induce.functor ≅ T.image.assembly :=
  (S.presentation.extendMapCell T.onPairs).iso

instance : T.restriction.hom.IsMonoidal :=
  (S.presentation.extendMapCell T.onPairs).compatible

def formula (g : G) (X : C) :
    T.induce.functor.obj (S.homogeneous.inclusion.obj ⟨g,X⟩) ≅ T.base.obj X ⊗ T.image.line g :=
  T.restriction.app ⟨g,X⟩

theorem formula_natural (g : G) {X Y : C} (f : X ⟶ Y) :
    T.induce.functor.map (S.homogeneous.inclusion.map ((S.tag g).map f)) ≫ (T.formula g Y).hom =
      (T.formula g X).hom ≫ T.base.map f ▷ T.image.line g := by
  have t := T.restriction.hom.naturality (X := ⟨g,X⟩) (Y := ⟨g,Y⟩) ((S.tag g).map f)
  have h : T.image.assembly.map ((S.tag g).map f) = T.base.map f ▷ T.image.line g :=
    OrthogonalSum.fold_map T.image.slice f
  rw [h] at t
  exact t

end Mapping

end CatLib.CrossedSystem.LinearData
