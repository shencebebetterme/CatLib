/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:49:24 +08:00
-/
module

public import CatLib.FusionCategory.Grading.HomogeneousCancellation
public import CatLib.TensorCategory.Module.LineatorUnit
public import CatLib.TensorCategory.Module.BimoduleFunctors

/-!
# Tensor translations between components of a grading

Left tensoring gives a fully faithful functor from `C_h` to the category
of right module functors from `C_g` to `C_{hg}` when the grading is faithful.
This is the morphism part of Gelaki–Naidu–Nikshych, (21).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits MonoidalOpposite
open scoped Classical MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    {g h l : G}
local notation "D" => γ.Component 1
local notation "Q" g:max => γ.component k C g
local notation "M" g:max => γ.Component g
local notation "H" g:max l:max => ModuleFunctor (γ.Component 1)ᴹᵒᵖ (γ.Component g) (γ.Component l)
local notation "B" g:max l:max => BimoduleFunctor (γ.Component 1) (γ.Component 1)
    (γ.Component g) (γ.Component l)

/-- The restriction of tensoring by a homogeneous object. -/
def tensorOn (e : h*g = l) (Z : M h) : M g ⥤ M l where
  obj X := ⟨Z.obj ⊗ X.obj, e ▸ γ.tensor_support Z.property X.property⟩
  map f := (Q l).homMk (Z.obj ◁ f.hom)
  map_id _ := (Q l).hom_ext (whiskerLeft_id ..)
  map_comp _ _ := (Q l).hom_ext (whiskerLeft_comp ..)

/-- The ambient associator supplies the right module structure. -/
@[instance_reducible] def tensorOnLinear (e : h*g = l) (Z : M h) :
    (γ.tensorOn e Z).LeftLinear (D)ᴹᵒᵖ := by
  refine ModuleLineator.ofTensor (γ.tensorOn e Z)
    (fun A X => (Q l).isoMk (α_ Z.obj X.obj A.unmop.obj)) ?_ ?_ ?_
  · intro A A' f X
    exact (Q l).hom_ext (associator_naturality_right _ _ f.unmop.hom)
  · intro A X X' f
    exact (Q l).hom_ext (associator_naturality_middle _ f.hom _)
  · intro A B' X
    exact (Q l).hom_ext (pentagon Z.obj X.obj B'.unmop.obj A.unmop.obj).symm

/-- Tensoring on the left, viewed as a functor into right module functors. -/
def componentTranslations (e : h*g = l) : M h ⥤ H g l where
  obj Z := { toFunctor := γ.tensorOn e Z, linear := γ.tensorOnLinear e Z }
  map f := {
    hom := {
      app X := (Q l).homMk (f.hom ▷ X.obj)
      naturality _ _ p := (Q l).hom_ext (whisker_exchange f.hom p.hom) }
    comm A X := (Q l).hom_ext (associator_naturality_left f.hom X.obj A.unmop.obj).symm }
  map_id X := ModuleFunctor.Hom.ext (NatTrans.ext
    (funext fun Y => (Q l).hom_ext (id_whiskerRight X.obj Y.obj)))
  map_comp f p := ModuleFunctor.Hom.ext (NatTrans.ext
    (funext fun Y => (Q l).hom_ext (comp_whiskerRight f.hom p.hom Y.obj)))

variable (hf : γ.IsFaithful) (e : h*g = l)
include hf in
theorem translation_map_exists {Z W : M h}
    (a : (γ.componentTranslations e).obj Z ⟶ (γ.componentTranslations e).obj W) :
    ∃! f : Z ⟶ W, (γ.componentTranslations e).map f = a := by
  obtain ⟨f,eq,_⟩ := γ.existsUnique_component_map_on (U := Z.obj) (V := W.obj) hf g
    (fun X hx => (a.hom.app ⟨X,hx⟩).hom)
    (fun hx hy u => congrArg InducedCategory.Hom.hom (a.hom.naturality
      ((Q g).homMk (X := ⟨_,hx⟩) (Y := ⟨_,hy⟩) u)))
    (fun X Y hx hy _ => by
      apply (Iso.eq_inv_comp ..).mpr
      exact congrArg InducedCategory.Hom.hom (a.comm (mop ⟨Y,hy⟩) ⟨X,hx⟩))
  refine ⟨(Q h).homMk f, ModuleFunctor.Hom.ext (NatTrans.ext
    (funext fun X => (Q l).hom_ext (eq X.obj X.property).symm)), ?_⟩
  intro p hp
  apply (Q h).hom_ext
  apply γ.cancel_component hf g
  intro X hx
  exact (congrArg (fun t => (t.hom.app ⟨X,hx⟩).hom) hp).trans (eq X hx)

/-- Right module maps between left translations have a unique coefficient. -/
def componentTranslationsFullyFaithful : (γ.componentTranslations e).FullyFaithful where
  preimage a := (γ.translation_map_exists hf e a).choose
  map_preimage a := (γ.translation_map_exists hf e a).choose_spec.1
  preimage_map f := ((γ.translation_map_exists hf e _).choose_spec.2 f rfl).symm

end CatLib.FusionGrading
