/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:39:51 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Coherence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # Recognizing free equivariant objects

An arrow `i : X ⟶ U V` is universal if its translates exhibit `U V`
as the coproduct of the translates of `X`. No particular choice of
coproduct or restriction on the order of the group is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Category Limits CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
    {X : C} {V : EquivariantObject G C} (i : X ⟶ V.obj)

/-- The translates `T g i ≫ u g` of a single arrow give a cocone on the orbit. -/
def orbitCofan : Cofan (fun g : G => (act C g).obj X) :=
  Cofan.mk V.obj (fun g => (act C g).map i ≫ (V.u g).hom)

@[reassoc]
theorem orbitCofan_shift (g h : G) :
    (act C g).map ((orbitCofan (V := V) i).inj h) ≫ (V.u g).hom =
      (mulIso C g h).hom.app X ≫ (orbitCofan (V := V) i).inj (g * h) := by
  change (act C g).map ((act C h).map i ≫ (V.u h).hom) ≫ _ =
    _ ≫ (act C (g * h)).map i ≫ _
  rw [Functor.map_comp, assoc, V.mul, ← (mulIso C g h).hom.naturality_assoc i]
  rfl

variable (c : IsColimit (orbitCofan (V := V) i))
include c

/-- Extend an arrow to an equivariant map by prescribing all translates
on the summands of the orbit coproduct. -/
def orbitDesc {Y : EquivariantObject G C} (f : X ⟶ Y.obj) : V ⟶ Y where
  hom := Cofan.IsColimit.desc c (orbitCofan (V := Y) f).inj
  comm g := by
    apply (isColimitOfPreserves (act C g) c).hom_ext
    intro j
    change (act C g).map ((orbitCofan (V := V) i).inj j.as) ≫ _ =
      (act C g).map ((orbitCofan (V := V) i).inj j.as) ≫ _
    rw [orbitCofan_shift_assoc, Cofan.IsColimit.fac, ← assoc, ← Functor.map_comp,
      Cofan.IsColimit.fac, orbitCofan_shift]

/-- Maps out of `V` correspond to arbitrary underlying maps out of `X`
via restriction along `i`. -/
theorem orbitFree (Y : EquivariantObject G C) :
    Function.Bijective (fun p : V ⟶ Y => i ≫ p.hom) := by
  constructor
  · intro f g e
    apply Hom.ext
    apply Cofan.IsColimit.hom_ext c
    intro j
    change ((act C j).map i ≫ (V.u j).hom) ≫ _ = ((act C j).map i ≫ (V.u j).hom) ≫ _
    rw [assoc, assoc, f.comm, g.comm, ← assoc, ← assoc ((act C j).map i) ((act C j).map g.hom),
      ← Functor.map_comp, ← Functor.map_comp, show i ≫ f.hom = i ≫ g.hom from e]
  · intro f
    refine ⟨orbitDesc i c f, ?_⟩
    apply (cancel_epi ((oneIso G C).hom.app X)).mp
    have h := Cofan.IsColimit.fac c (orbitCofan (V := Y) f).inj 1
    change ((act C (1 : G)).map i ≫ (V.u 1).hom) ≫ _ =
      (act C (1 : G)).map f ≫ (Y.u 1).hom at h
    rw [u_one, u_one, (oneIso G C).hom.naturality, (oneIso G C).hom.naturality f,
      assoc] at h
    exact h

end CatLib.EquivariantObject
