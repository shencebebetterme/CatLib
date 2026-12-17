/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:02:52 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.SourceAction
public import CatLib.TwoCategory.StateSum.Pivotal.Circular
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Transport of identity-strand coupons

A strand `f : X ⟶ Y` acts on coupons by inserting one at the source
and taking a right trace. This respects composition, isomorphisms of
strands, and pseudofunctors preserving the planar adjunctions.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] {X Y : B}
    {f : X ⟶ Y}

variable {A C : Type*} [Bicategory A] [Bicategory C] {P : Planar B} {Z : B}

/-- The action of a pseudofunctor on `End(𝟙 X)`, using its unit comparison. -/
def mapRegion (T : B ⥤ᵖ C) (z : 𝟙 X ⟶ 𝟙 X) : 𝟙 (T.obj X) ⟶ 𝟙 (T.obj X) :=
  (T.mapId X).inv ≫ T.map₂ z ≫ (T.mapId X).hom

@[simp] theorem mapRegion_id (T : B ⥤ᵖ C) (X : B) :
    mapRegion T (𝟙 (𝟙 X)) = 𝟙 (𝟙 (T.obj X)) := by simp [mapRegion]

theorem mapRegion_comp (T : A ⥤ᵖ B) (U : B ⥤ᵖ C) {a : A} (z : 𝟙 a ⟶ 𝟙 a) :
    mapRegion (T.comp U) z = mapRegion U (mapRegion T z) := by
  simp [mapRegion]
  rfl

theorem map_sourceAction (T : B ⥤ᵖ C) (z : 𝟙 X ⟶ 𝟙 X) (f : X ⟶ Y) :
    T.map₂ (sourceAction z f) = sourceAction (mapRegion T z) (T.map f) := by
  rw [sourceAction, T.map₂_comp, T.map₂_comp, T.map₂_whisker_right, T.map₂_left_unitor]
  apply (cancel_epi (T.map₂ (λ_ f).hom)).mp
  rw [← Category.assoc, ← T.map₂_comp, Iso.hom_inv_id, T.map₂_id, T.map₂_left_unitor]
  simp [sourceAction, mapRegion]

@[simp] theorem sourceAction_unit (z : 𝟙 X ⟶ 𝟙 X) : sourceAction z (𝟙 X) = z := by
  unfold sourceAction
  bicategory

theorem sourceAction_comp (z : 𝟙 X ⟶ 𝟙 X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    sourceAction z (f ≫ g) = sourceAction z f ▷ g := by
  unfold sourceAction
  bicategory

/-- Right trace transfer `z ↦ trR(z ▷ f)`. -/
def Planar.transfer (P : Planar B) (f : X ⟶ Y) (z : 𝟙 X ⟶ 𝟙 X) : 𝟙 Y ⟶ 𝟙 Y :=
  (P.dual f).right (sourceAction z f)

/-- Isomorphic paths induce equal transfers by cyclicity. -/
theorem Planar.transfer_iso (P : Planar B) {g : X ⟶ Y} (e : f ≅ g) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer f z = P.transfer g z := by
  have h := P.cyclic_right (sourceAction z f ≫ e.hom) e.inv
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, sourceAction_naturality,
    Iso.inv_hom_id_assoc] at h
  exact h

namespace Compatible
variable (c : Compatible P)
include c

theorem transfer_id (z : 𝟙 X ⟶ 𝟙 X) : P.transfer (𝟙 X) z = z := by
  rw [Planar.transfer, (c.identity X).right, Ambi.identity_right, sourceAction_unit]

theorem transfer_comp (f : X ⟶ Y) (g : Y ⟶ Z) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (f ≫ g) z = P.transfer g (P.transfer f z) := by
  rw [Planar.transfer, (c.comp f g).right, sourceAction_comp, Ambi.comp_right]
  rfl

omit c in
theorem transfer_map {T : B ⥤ᵖ B} (s : Preserves P T) (f : X ⟶ Y) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (T.map f) (mapRegion T z) = mapRegion T (P.transfer f z) := by
  rw [Planar.transfer, ← map_sourceAction, (s f).right, Ambi.map_right]
  rfl

/-- A transport followed by its inverse has trivial transfer. -/
theorem transfer_cancel (p : X = Y) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (eqToHom p.symm) (P.transfer (eqToHom p) z) = z := by
  subst Y
  simp only [eqToHom_refl, c.transfer_id]

/-- Unit transport along equal pseudofunctors. -/
theorem transfer_mapRegion {T U : A ⥤ᵖ B} (e : T = U) {a : A} (z : 𝟙 a ⟶ 𝟙 a) :
    P.transfer (eqToHom (congrArg (fun F : A ⥤ᵖ B => F.obj a) e)) (mapRegion T z) =
      mapRegion U z := by
  subst U
  exact c.transfer_id _

/-- Transport both ends of a strand along object equalities. -/
theorem transfer_square {W : B} {g : Z ⟶ W} {p : X = Z} {q : Y = W}
    (e : f ≫ eqToHom q = eqToHom p ≫ g) (z : 𝟙 X ⟶ 𝟙 X) :
    P.transfer (eqToHom q) (P.transfer f z) =
      P.transfer g (P.transfer (eqToHom p) z) := by
  rw [← c.transfer_comp, ← c.transfer_comp, e]

end Compatible
end CatLib.TwoCategory.StateSum
