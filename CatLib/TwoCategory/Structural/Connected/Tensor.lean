/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:16:55 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Component
public import CatLib.TwoCategory.Fusion
public import CatLib.TwoCategory.Modules.Embedding

/-! # The canonical Gray monoid on the unit component

Restrict the original cubical tensor to the full bicategory generated
by the unit. The tensor of two condensates is again a condensate.
The pseudofunctor constraints are inherited, so strict associativity
and both unit laws hold on all cells and compositors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
universe w v u
variable {B : Type u} [Bicategory.{w,v} B]

namespace Component

/-- Restrict a pseudofunctor to a full source and a full subbicategory
of the target. This keeps all compositors unchanged. -/
def restrictAlong {A P : Type*} [Bicategory A] {G : B} (p : P → A)
    (F : A ⥤ᵖ B) (h : ∀ x, Nonempty (Condensation G (F.obj (p x)))) :
    letI := inducedBicategory p
    P ⥤ᵖ Component G := by
  letI := inducedBicategory p
  exact {
    obj X := ⟨F.obj (p X), h X⟩
    map {X Y} f := F.map (X := p X) (Y := p Y) f
    map₂ {X Y} _ _ η := F.map₂ (a := p X) (b := p Y) η
    map₂_id {X Y} := F.map₂_id (a := p X) (b := p Y)
    map₂_comp {X Y} := F.map₂_comp (a := p X) (b := p Y)
    mapId X := F.mapId (p X)
    mapComp {X Y Z} := F.mapComp (a := p X) (b := p Y) (c := p Z)
    map₂_whisker_left {X Y Z} := F.map₂_whisker_left (a := p X) (b := p Y) (c := p Z)
    map₂_whisker_right {X Y Z} := F.map₂_whisker_right (a := p X) (b := p Y) (c := p Z)
    map₂_associator {W X Y Z} :=
      F.map₂_associator (a := p W) (b := p X) (c := p Y) (d := p Z)
    map₂_left_unitor {X Y} := F.map₂_left_unitor (a := p X) (b := p Y)
    map₂_right_unitor {X Y} := F.map₂_right_unitor (a := p X) (b := p Y) }

theorem restrict_congr {A P : Type*} [Bicategory A] {G : B} (p : P → A)
    {F H : A ⥤ᵖ B} (e : F = H)
    (h : ∀ x, Nonempty (Condensation G (F.obj (p x))))
    (t : ∀ x, Nonempty (Condensation G (H.obj (p x)))) :
    restrictAlong p F h = restrictAlong p H t := by
  subst H
  rfl

end Component

namespace Gray.MonoidStructure
variable [Strict B] (G : MonoidStructure B)
local notation "C" => Component G.unit

/-- First change the right tensor factor, then the left one. -/
theorem tensor_condenses (X Y : C) :
    Nonempty (Condensation G.unit (G.tensor.obj (X.obj,Y.obj))) := by
  let c := X.condenses.some.map (rightTensor G Y.obj)
  have h : Nonempty (Condensation (G.tensor.obj (G.unit,Y.obj)) (G.tensor.obj (X.obj,Y.obj))) :=
    ⟨c⟩
  rw [G.left_obj] at h
  exact ⟨Y.condenses.some.comp h.some⟩

/-- The restricted tensor pseudofunctor. -/
def componentTensor : C × C ⥤ᵖ C :=
  Component.restrictAlong (fun p : C × C => (p.1.obj,p.2.obj)) G.tensor
    (fun p => G.tensor_condenses p.1 p.2)

/-- The unit component of any Gray monoid inherits its Gray monoid
structure, including cubicality. -/
def unitComponent : MonoidStructure C where
  unit := Component.base G.unit
  tensor := G.componentTensor
  cubical := {
    normal X := G.cubical.normal (X.1.obj, X.2.obj)
    fst {a b c d e} := G.cubical.fst
      (a := a.obj) (b := b.obj) (c := c.obj) (d := d.obj) (e := e.obj)
    snd {a b c d e} := G.cubical.snd
      (a := a.obj) (b := b.obj) (c := c.obj) (d := d.obj) (e := e.obj) }
  assoc := Component.restrict_congr
    (fun p : (C × C) × C => ((p.1.1.obj,p.1.2.obj),p.2.obj)) G.assoc
    (fun p => G.tensor_condenses (G.componentTensor.obj p.1) p.2)
    (fun p => G.tensor_condenses p.1.1 (G.componentTensor.obj (p.1.2,p.2)))
  left := Component.restrict_congr Component.obj G.left
    (fun X => G.tensor_condenses (Component.base G.unit) X) Component.condenses
  right := Component.restrict_congr Component.obj G.right
    (fun X => G.tensor_condenses X (Component.base G.unit)) Component.condenses

/-- The tensor product acts on each hom category by the ambient tensor.
Consequently it retains linearity over the same field. -/
theorem componentLinear {k : Type*} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] (l : TensorLinear k G) :
    TensorLinear k G.unitComponent where
  left_add X Y Z := l.left_add X.obj Y.obj Z.obj
  right_add X Y Z := l.right_add X.obj Y.obj Z.obj
  left_linear X Y Z := l.left_linear X.obj Y.obj Z.obj
  right_linear X Y Z := l.right_linear X.obj Y.obj Z.obj

end Gray.MonoidStructure
end CatLib.TwoCategory
