/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:55:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TranslationEquivalence
public import CatLib.CategoryTheory.Monoidal.TensorLineator
public import CatLib.TensorCategory.Module.BimoduleTransport

/-!
# Left tensoring by a relative central object

The inverse half-braiding supplies the missing left lineator in (19) of
Gelaki–Naidu–Nikshych. Interchange with the right action is the
associativity identity for a crossing with a right-hand spectator.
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
open TensorLineator MonoidalLeftAction
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))

/-- Relative central objects supported in a specified degree. -/
def relativeSupport (h : G) : ObjectProperty R := fun Z => γ.component k C h Z.1

/-- The category `Z_D(C_h)` of relative half-braidings supported on `C_h`. -/
abbrev RelativePiece (h : G) := (γ.relativeSupport h).FullSubcategory

local notation "S" h:max => γ.relativeSupport h
local notation "ZC" h:max => γ.RelativePiece h

/-- Forget the crossing while keeping the degree. -/
def pieceForget (h : G) : ZC h ⥤ M h where
  obj Z := ⟨Z.obj.1,Z.property⟩
  map f := (Q h).homMk f.hom.f

theorem inverse_square {X X' Y Y' : C} (d : X ≅ Y) (e : X' ≅ Y')
    (u : X ⟶ X') (v : Y ⟶ Y') :
    u ≫ e.hom = d.hom ≫ v ↔ d.inv ≫ u = v ≫ e.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]

/-- Left multiplication by a central object is also left linear.
The right lineator is already present in `componentTranslations`. -/
@[instance_reducible] def leftTensorLinear (e : h*g = l) (Z : ZC h) :
    (γ.tensorOn e ((γ.pieceForget h).obj Z)).LeftLinear D := by
  refine ModuleLineator.ofTensor (C := D) _
    (fun A X => (Q l).isoMk (moveIso (Z.obj.2.β A).symm X.obj)) ?_ ?_ ?_
  · intro A A' f X
    apply (Q l).hom_ext
    exact (move_left_iff _ _ f.hom X.obj).mpr
      (congrArg (· ▷ X.obj) ((inverse_square (Z.obj.2.β A) (Z.obj.2.β A')
        (Z.obj.1 ◁ f.hom) (f.hom ▷ Z.obj.1)).mp (Z.obj.2.naturality f)).symm)
  · intro A X X' f
    exact (Q l).hom_ext (move_natural (Z.obj.2.β A).inv f.hom)
  · intro A B' X
    apply (Q l).hom_ext
    let d := (Z.obj.2.β A).symm
    let b := (Z.obj.2.β B').symm
    let u := (Z.obj.2.β (A ⊗ B')).symm
    have eq := (inverse_hexagon_iff d b u).mpr (RelativeCenter.inclusion_hexagon Z.obj A B')
    have t := (move_tensor_iff d.hom b.hom u.hom X.obj).mpr (congrArg (· ▷ X.obj) eq)
    change (α_ A.obj B'.obj (Z.obj.1 ⊗ X.obj)).inv ≫ move u.hom X.obj =
      A.obj ◁ move b.hom X.obj ≫ move d.hom (B'.obj ⊗ X.obj) ≫ Z.obj.1 ◁ (α_ A.obj B'.obj X.obj).inv
    rw [Iso.inv_comp_eq]
    apply (cancel_mono (Z.obj.1 ◁ (α_ A.obj B'.obj X.obj).hom)).mp
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
    exact t

/-- The bimodule functor `Z ⊗ -` on a homogeneous component. -/
def leftTensorBimodule (e : h*g = l) (Z : ZC h) : B g l where
  toFunctor := γ.tensorOn e ((γ.pieceForget h).obj Z)
  linear := γ.leftTensorLinear e Z
  rightLinear := γ.tensorOnLinear e _
  interchange A X Y := (Q l).hom_ext (move_interchange (Z.obj.2.β A).inv X.obj Y.obj)

/-- The functor `L_{g,h}` of (19). -/
def leftTranslations (e : h*g = l) : ZC h ⥤ B g l where
  obj := γ.leftTensorBimodule e
  map {Z W} f := {
    hom := ((γ.componentTranslations e).map ((γ.pieceForget _).map f)).hom
    right := ((γ.componentTranslations e).map ((γ.pieceForget _).map f)).comm
    left A X := by
      apply (Q l).hom_ext
      exact ((move_middle_iff (Z.obj.2.β A).inv (W.obj.2.β A).inv f.hom.f X.obj).mpr
        (congrArg (· ▷ X.obj) ((inverse_square (Z.obj.2.β A) (W.obj.2.β A)
          (f.hom.f ▷ A.obj) (A.obj ◁ f.hom.f)).mp (f.hom.comm A)).symm)).symm }
  map_id Z := BimoduleFunctor.Hom.ext
    (congrArg ModuleFunctor.Hom.hom ((γ.componentTranslations e).map_id ((γ.pieceForget _).obj Z)))
  map_comp f p := BimoduleFunctor.Hom.ext
    (congrArg ModuleFunctor.Hom.hom ((γ.componentTranslations e).map_comp
      ((γ.pieceForget _).map f) ((γ.pieceForget _).map p)))

variable (hf : γ.IsFaithful) (e : h*g = l)
include hf in
theorem leftTranslations_map_exists {Z W : ZC h}
    (a : (γ.leftTranslations e).obj Z ⟶ (γ.leftTranslations e).obj W) :
    ∃! f : Z ⟶ W, (γ.leftTranslations e).map f = a := by
  obtain ⟨p,hp,up⟩ := γ.translation_map_exists hf e (Z := (γ.pieceForget _).obj Z)
    (W := (γ.pieceForget _).obj W) a.asRight
  have app (X : M g) : (a.hom.app X).hom = p.hom ▷ X.obj :=
    congrArg (fun t => (t.hom.app X).hom) hp.symm
  have comm (A : D) :
      p.hom ▷ A.obj ≫ (W.obj.2.β A).hom = (Z.obj.2.β A).hom ≫ A.obj ◁ p.hom := by
    apply (inverse_square (Z.obj.2.β A) (W.obj.2.β A) _ _).mpr
    symm
    apply γ.cancel_component hf g
    intro X hx
    apply (move_middle_iff (Z.obj.2.β A).inv (W.obj.2.β A).inv p.hom X).mp
    let m : M g := ⟨X,hx⟩
    have t := congrArg InducedCategory.Hom.hom (a.left A m)
    change move (Z.obj.2.β A).inv X ≫ (a.hom.app (A ⊙ₗ m)).hom =
      A.obj ◁ (a.hom.app m).hom ≫ move (W.obj.2.β A).inv X at t
    rw [app, app] at t
    exact t.symm
  refine ⟨(S h).homMk ⟨p.hom,comm⟩, BimoduleFunctor.Hom.ext (congrArg ModuleFunctor.Hom.hom hp), ?_⟩
  intro q hq
  apply (S h).hom_ext
  apply RelativeCenter.Hom.ext
  exact congrArg InducedCategory.Hom.hom (up ((γ.pieceForget h).map q)
    (congrArg BimoduleFunctor.Hom.asRight hq))

/-- A bimodule morphism comes from a unique relative central map. -/
def leftTranslationsFullyFaithful : (γ.leftTranslations e).FullyFaithful where
  preimage a := (γ.leftTranslations_map_exists hf e a).choose
  map_preimage a := (γ.leftTranslations_map_exists hf e a).choose_spec.1
  preimage_map f := ((γ.leftTranslations_map_exists hf e _).choose_spec.2 f rfl).symm

end CatLib.FusionGrading
