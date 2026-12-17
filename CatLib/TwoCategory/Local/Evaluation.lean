/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:46:20 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.Regular
public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor

/-! # Evaluating a local module functor at the tensor unit

The orbit of a transparent object is a local functor out of the
regular module. Applied to the regular target this computes the
loops on the distinguished object as the Müger center.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [MultifusionCategory k C] [BraidedCategory C]
  (M : BraidedModCat.{v,u} k C)

/-- Objects with trivial holonomy for every label. -/
def transparent : ObjectProperty M.base.carrier :=
  fun m => ∀ X : C, M.σ X m = 𝟙 _

/-- The value at the unit of a local functor has trivial holonomy. -/
theorem transparent_eval (F : regular k C ⟶ M) :
    M.transparent (F.obj.obj.toFunctor.obj (𝟙_ C)) := by
  intro X
  have e := F.property X (𝟙_ C)
  have t : (regular k C).σ X (𝟙_ C) = 𝟙 _ := (Centralizes.unit_left X).symm
  rw [t, CategoryTheory.Functor.map_id, Category.comp_id] at e
  exact (cancel_mono (μₗ F.obj.obj.toFunctor X (𝟙_ C))).mp (by rw [Category.id_comp]; exact e)

/-- Restricting the slide equation to a transparent object gives
the holonomy square for its orbit. -/
theorem transparent_slide {m : M.base} (h : M.transparent m) (X Y : C) :
    M.σ X (Y ⊙ₗ m) ≫ (αₗ X Y m).inv =
      (αₗ X Y m).inv ≫ (actionRight C m).map (doubleBraiding X Y).hom := by
  have e := congrArg Iso.hom (M.braiding.property.slide X Y m)
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom] at e
  have t := h X
  unfold σ at t
  erw [t, CategoryTheory.Functor.map_id, Category.comp_id] at e
  apply (cancel_mono ((ActionIso.cross Y X m).inv ≫ (αₗ Y X m).hom)).mp
  rw [Category.assoc]
  refine e.trans ?_
  simp [doubleBraiding, ActionIso.cross, Category.assoc]

/-- The orbit is right exact and linear by the module axioms. -/
def orbit (m : M.transparent.FullSubcategory) : regular k C ⟶ M :=
  ⟨(⟨actionRightModuleFunctor m.obj,
      LinearModuleCategory.rightExact_right (k := k) m.obj,
      LinearModuleCategory.linear_right (k := k) m.obj⟩ : RightExactModuleFunctor C C M.base.carrier k),
   M.transparent_slide m.property⟩

/-- Evaluation takes local functors into the full transparent subcategory. -/
def evaluateUnit : (regular k C ⟶ M) ⥤ M.transparent.FullSubcategory :=
  M.transparent.lift ((preserves (regular k C) M).ι ⋙ (ModCat.regularHom M.base).functor)
    (M.transparent_eval)

/-- The inverse is given on objects and arrows by the action. -/
def orbitFunctor : M.transparent.FullSubcategory ⥤ (regular k C ⟶ M) where
  obj := M.orbit
  map f := ObjectProperty.homMk
    (ObjectProperty.homMk ((ModuleFunctor.regularAction C M.base).map f.hom))
  map_id m := ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ ((ModuleFunctor.regularAction C M.base).map_id m.obj))
  map_comp f g := ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ ((ModuleFunctor.regularAction C M.base).map_comp f.hom g.hom))

/-- Local functors out of the regular module classify transparent objects. -/
def regularHom : (regular k C ⟶ M) ≌ M.transparent.FullSubcategory := by
  let e := ModuleFunctor.regularEquivalence C M.base.carrier
  refine CategoryTheory.Equivalence.mk M.evaluateUnit M.orbitFunctor
    (NatIso.ofComponents (fun F => ObjectProperty.isoMk _
      (ObjectProperty.isoMk _ (e.unitIso.app F.obj.obj))) ?_)
    (NatIso.ofComponents (fun m => M.transparent.isoMk (e.counitIso.app m.obj)) ?_)
  · intro F G f
    exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (e.unitIso.hom.naturality f.hom.hom))
  · intro m n f
    exact ObjectProperty.hom_ext _ (e.counitIso.hom.naturality f.hom)

end CatLib.TwoCategory.TwoVect.BraidedModCat
