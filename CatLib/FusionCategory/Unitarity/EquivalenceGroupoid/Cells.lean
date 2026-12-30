/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:09:54 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.EquivalenceGroupoid.Objects
public import CatLib.FusionCategory.Unitarity.Transformations
public import Mathlib.CategoryTheory.Groupoid

/-! # The hom groupoids of tensor equivalences -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary.EquivalenceGroupoid
open CategoryTheory
universe v u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {b d : Bool} {k : Arrows}

variable {X Y Z W : Obj.{v,u} b d k}

structure Cell (F G : Arrow X Y) where
  iso : F.obj ≅ G.obj
  mon : iso.hom.IsMonoidal

attribute [instance] Cell.mon

theorem Cell.ext {F G : Arrow X Y} {a c : Cell F G} (h : a.iso.hom = c.iso.hom) : a = c := by
  have e := Iso.ext h
  cases a
  cases c
  congr

/-- All monoidal comparisons in the unitary bicategory are unitary. -/
theorem Cell.unitary {F G : Arrow X Y} (a : Cell F G) (t : d = true) :
    letI := Y.unitary t
    ∀ A : X.carrier, IsUnitaryIso (a.iso.app A) := by
  let := X.unitary t
  let := Y.unitary t
  exact unitary_comparison (F.unitary t) (G.unitary t) a.iso

instance : Groupoid (Arrow X Y) where
  Hom := Cell
  id F := ⟨Iso.refl F.obj, inferInstanceAs (NatTrans.IsMonoidal (𝟙 F.obj))⟩
  comp a c := ⟨a.iso ≪≫ c.iso, inferInstanceAs (NatTrans.IsMonoidal (a.iso.hom ≫ c.iso.hom))⟩
  inv a := ⟨a.iso.symm, inferInstanceAs (NatTrans.IsMonoidal a.iso.inv)⟩
  id_comp a := Cell.ext (Category.id_comp a.iso.hom)
  comp_id a := Cell.ext (Category.comp_id a.iso.hom)
  assoc a c e := Cell.ext (Category.assoc a.iso.hom c.iso.hom e.iso.hom)
  inv_comp a := Cell.ext a.iso.inv_hom_id
  comp_inv a := Cell.ext a.iso.hom_inv_id

def cellIso {F G : Arrow X Y} (i : F.obj ≅ G.obj) [m : i.hom.IsMonoidal] : F ≅ G :=
  ⟨⟨i,m⟩,⟨i.symm,inferInstanceAs (NatTrans.IsMonoidal i.inv)⟩,
   Cell.ext i.hom_inv_id, Cell.ext i.inv_hom_id⟩

end CatLib.Unitary.EquivalenceGroupoid
