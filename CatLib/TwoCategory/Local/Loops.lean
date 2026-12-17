/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:48:10 +08:00
-/
module

public import CatLib.TwoCategory.Local.Evaluation

/-! # The local endomorphisms of the regular module

Composition of local functors corresponds to tensor product in the
Müger center. The comparison is right translation, with associator
as tensorator in diagrammatic composition order.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C]
  [MultifusionCategory k C] [BraidedCategory C]

theorem regular_transparent_iff (X : C) :
    (regular k C).transparent X ↔ braidedCentralizer (⊤ : ObjectProperty C) X :=
  ⟨fun h Y _ => Centralizes.symm (h Y), fun h Y => (h Y trivial).symm⟩

/-- A transparent object acts by local right translation. -/
def translation : MugerCenter C ⥤ EndMonoidal (regular k C) :=
  (preserves (regular k C) (regular k C)).lift
    ((braidedCentralizer (⊤ : ObjectProperty C)).ι ⋙ (ModCat.regularEnd k C).functor)
    (fun X => (regular k C).transparent_slide ((regular_transparent_iff k C X.obj).mpr X.property))

instance : (translation k C).IsEquivalence where
  full := by
    constructor
    intro X Y f
    obtain ⟨g, e⟩ := (ModCat.regularEnd k C).functor.map_surjective
      (X := X.obj) (Y := Y.obj) f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ e⟩
  faithful := by
    constructor
    intro X Y f g e
    exact ObjectProperty.hom_ext _ ((ModCat.regularEnd k C).functor.map_injective
      (congrArg (fun η => η.hom) e))
  essSurj := by
    constructor
    intro F
    exact ⟨⟨F.obj.obj.toFunctor.obj (𝟙_ C),
      (regular_transparent_iff k C _).mp ((regular k C).transparent_eval F)⟩,
      ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (ModuleFunctor.regularComparison F.obj.obj))⟩⟩

/-- The Müger center computes the loops based at the regular module. -/
def regularLoops : MugerCenter C ≌ EndMonoidal (regular k C) :=
  (translation k C).asEquivalence

instance : (regularLoops k C).functor.Monoidal := by
  let T := (ModCat.regularEnd k C).functor
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := ObjectProperty.isoMk _ (Functor.Monoidal.εIso T)
    μIso X Y := ObjectProperty.isoMk _ (Functor.Monoidal.μIso T X.obj Y.obj)
    μIso_hom_natural_left := fun f Z => ObjectProperty.hom_ext _
      (Functor.LaxMonoidal.μ_natural_left T f.hom Z.obj)
    μIso_hom_natural_right := fun Z f => ObjectProperty.hom_ext _
      (Functor.LaxMonoidal.μ_natural_right T Z.obj f.hom)
    associativity := fun X Y Z => ObjectProperty.hom_ext _
      (Functor.LaxMonoidal.associativity T X.obj Y.obj Z.obj)
    left_unitality := fun X => ObjectProperty.hom_ext _
      (Functor.LaxMonoidal.left_unitality T X.obj)
    right_unitality := fun X => ObjectProperty.hom_ext _
      (Functor.LaxMonoidal.right_unitality T X.obj) }

end CatLib.TwoCategory.TwoVect.BraidedModCat
