/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:54:50 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Push

/-! # Comparison cells in one slot of the tensor pseudofunctor

The two `Pasting.slot` operations distribute over stacked squares.
For the first slot we tensor the varying square with the identity.
For the second slot the varying first wire meets the same multiplication
or unit in each row. The complete compositor of the tensor pseudofunctor
is retained in both calculations.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Square
variable {U V U' V' U'' V'' : B} {A X Y Z : B}
    {f : U ⟶ U'} {g : V ⟶ V'} {f' : U' ⟶ U''} {g' : V' ⟶ V''}
    {p : U ⟶ V} {p' : U' ⟶ V'} {p'' : U'' ⟶ V''}
    {u : f ≫ p' ≅ p ≫ g} {v : f' ≫ p'' ≅ p' ≫ g'}

theorem stack_identity (hu : IsIdentity u) (hv : IsIdentity v) :
    IsIdentity (stack u v) := by
  unfold stack
  simp only [Strict.associator_eqToIso]
  exact (IsIdentity.transport _).trans ((hv.left _).trans
    ((IsIdentity.transport _).symm.trans ((hu.right _).trans (.transport _))))

omit [Strict B] in
theorem change_identity {a : U ⟶ U'} {d : V ⟶ V'} {i : a ≅ f} {j : d ≅ g}
    (hu : IsIdentity u) (hi : IsIdentity i) (hj : IsIdentity j) :
    IsIdentity (change u i j) :=
  (hi.right _).trans (hu.trans (hj.symm.left _))

/-- A compositor between two fixed second wires equal to identities. -/
def onWire {A : B} (f : X ⟶ Y) (g : Y ⟶ Z) {j : A ⟶ A} (e : j = 𝟙 A) :
    G.map (f ≫ g) j ≅ G.map f j ≫ G.map g j :=
  G.cellIso (Iso.refl (f ≫ g)) (eqToIso (by rw [e, Category.id_comp])) ≪≫ G.split f j g j

theorem onWire_id (f : X ⟶ Y) (g : Y ⟶ Z) {j : A ⟶ A} (e : j = 𝟙 A) :
    IsIdentity (onWire (G := G) f g e) := by
  subst j
  exact (((show IsIdentity (Iso.refl (f ≫ g)) from ⟨rfl, rfl⟩).prod
    (IsIdentity.transport _)).map G.tensor).trans (G.cubical.snd f (𝟙 A) g)


section
variable {C D : B} {m : C ⟶ D} {w : C ⟶ C} {j : D ⟶ D}
    {e : m ≫ j ≅ w ≫ m}

/-- The square before application of the Gray tensor. -/
def across (f : X ⟶ Y) (e : m ≫ j ≅ w ≫ m) :
    (show (X,C) ⟶ (Y,C) from (f,w)) ≫ (show (Y,C) ⟶ (Y,D) from (𝟙 Y,m)) ≅
      (show (X,C) ⟶ (X,D) from (𝟙 X,m)) ≫ (show (X,D) ⟶ (Y,D) from (f,j)) :=
  (eqToIso ((Category.comp_id f).trans (Category.id_comp f).symm)).prod e.symm

theorem across_trivial (he : IsIdentity e) (f : X ⟶ Y) :
    IsIdentity (across f e) :=
  (IsIdentity.transport _).prod he.symm

theorem slot₂_push (he : IsIdentity e) (f : X ⟶ Y) :
    (Pasting.slot₂ G f e).symm = push G.tensor (across f e) := by
  have h : eqToIso (show G.map (𝟙 X ≫ f) (m ≫ j) = G.map f (m ≫ j) by rw [Category.id_comp]) ≪≫
      G.cellIso (Iso.refl f) e ≪≫
      eqToIso (show G.map f (w ≫ m) = G.map (f ≫ 𝟙 Y) (w ≫ m) by rw [Category.comp_id]) =
      (G.tensor.map₂Iso (across f e)).symm :=
    IsIdentity.unique ((IsIdentity.transport _).trans
      ((((show IsIdentity (Iso.refl f) from ⟨rfl,rfl⟩).prod he).map G.tensor).trans
        (.transport _))) ((across_trivial he f).map G.tensor).symm
  apply Iso.ext
  have k := congrArg Iso.inv h
  simp only [Iso.trans_inv, Iso.symm_inv] at k
  simp only [Pasting.slot₂, push, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Category.assoc] at k ⊢
  rw [← k]
  simp only [Category.assoc]
  rfl

/-- Composing two slides past a fixed 1-cell in the second variable. -/
theorem slot₂_stack (he : IsIdentity e) (hw : w = 𝟙 C) (hj : j = 𝟙 D)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Pasting.slot₂ G (f ≫ g) e).symm =
      change (stack (Pasting.slot₂ G f e).symm (Pasting.slot₂ G g e).symm)
        (onWire f g hw) (onWire f g hj) := by
  let i : (show (X,C) ⟶ (Z,C) from (f ≫ g,w)) ≅
      (show (X,C) ⟶ (Y,C) from (f,w)) ≫ (g,w) :=
    (Iso.refl (f ≫ g)).prod (eqToIso (by rw [hw, Category.id_comp]))
  let l : (show (X,D) ⟶ (Z,D) from (f ≫ g,j)) ≅
      (show (X,D) ⟶ (Y,D) from (f,j)) ≫ (g,j) :=
    (Iso.refl (f ≫ g)).prod (eqToIso (by rw [hj, Category.id_comp]))
  have hi : IsIdentity i := (show IsIdentity (Iso.refl (f ≫ g)) from ⟨rfl,rfl⟩).prod (.transport _)
  have hl : IsIdentity l := (show IsIdentity (Iso.refl (f ≫ g)) from ⟨rfl,rfl⟩).prod (.transport _)
  have d : across (f ≫ g) e = change (stack (across f e) (across g e)) i l :=
    IsIdentity.unique (across_trivial he _)
      (change_identity (stack_identity (across_trivial he f) (across_trivial he g)) hi hl)
  rw [slot₂_push he, slot₂_push he, slot₂_push he, d, push_stack_change]
  rfl

end

theorem slot₁_push (A : B) (u : f ≫ p' ≅ p ≫ g) :
    (Pasting.slot₁ G u.symm (𝟙 A)).symm =
      push (G.tensoringRight A).toPseudofunctor u := by
  let F := G.tensoringRight A
  have h : IsIdentity (F.mapComp f p') := ⟨_, F.mapComp_eq_eqToIso f p'⟩
  have k : IsIdentity (F.mapComp p g) := ⟨_, F.mapComp_eq_eqToIso p g⟩
  have a : HEq (Pasting.slot₁ G u.symm (𝟙 A)) (F.map₂Iso u.symm) :=
    ((G.cubical.snd p (𝟙 A) g).symm.dropFirst _).trans
      (((IsIdentity.transport _).dropFirst _).trans
        (((IsIdentity.transport _).trans (G.cubical.snd f (𝟙 A) p')).dropLast _))
  have d : HEq (push F.toPseudofunctor u).symm (F.map₂Iso u.symm) := by
    have e : (push F.toPseudofunctor u).symm =
        (F.mapComp p g).symm ≪≫ F.map₂Iso u.symm ≪≫ F.mapComp f p' := by
      apply Iso.ext
      simp [push]
    rw [e]
    exact (k.symm.dropFirst _).trans (h.dropLast _)
  exact congrArg Iso.symm (eq_of_heq (a.trans d.symm))

end Square
end CatLib.TwoCategory.Gray
