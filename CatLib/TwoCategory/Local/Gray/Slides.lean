/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:56:07 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Slot
public import CatLib.TwoCategory.Local.Gray.Composition

/-! # Coherence of the comparison with multiplication and unit

The multiplication slide has two parts. A strict rebracketing
identifies the source of the two tensorings, and a Gray square
slides the map across the multiplication. We stack these separately.
The same proof works for the unit by replacing the rebracketing
with the right unitor.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Square
open Crossing
variable {U V W U' V' W' : B}
    {f : U ⟶ U'} {g : V ⟶ V'} {j : W ⟶ W'}
    {p : U ⟶ V} {p' : U' ⟶ V'} {q : V ⟶ W} {q' : V' ⟶ W'}
    {u : f ≫ p' ≅ p ≫ g} {v : g ≫ q' ≅ q ≫ j}

/-- Whiskering a square with a strict change of boundary is pasting
with the corresponding identity square. -/
theorem front (hu : IsIdentity u)
    {a : (p ≫ q) ≫ j = p ≫ q ≫ j} {d : f ≫ p' ≫ q' = p ≫ g ≫ q'} :
    (pre p v.symm a d).symm = paste u v := by
  have e : (pre p v.symm a d).symm =
      eqToIso d ≪≫ whiskerLeftIso p v ≪≫ eqToIso a.symm := by
    apply Iso.ext
    simp [pre]
  rw [e]
  have k : IsIdentity ((α_ f p' q').symm ≪≫ whiskerRightIso u q' ≪≫ α_ p g q') := by
    simp only [Strict.associator_eqToIso]
    exact (IsIdentity.transport _).symm.trans ((hu.right _).trans (.transport _))
  have t : IsIdentity (α_ p q j).symm := by
    rw [Strict.associator_eqToIso]
    exact (IsIdentity.transport _).symm
  rw [(IsIdentity.transport d).unique k, (IsIdentity.transport a.symm).unique t]
  apply Iso.ext
  simp only [paste, Iso.trans_hom, Category.assoc]

omit [Strict B] in
theorem comp_id {U V W : B} {a : U ⟶ V} {d : V ⟶ W} (H : StrictPseudofunctor B B) :
    IsIdentity (H.mapComp a d) := ⟨_, H.mapComp_eq_eqToIso a d⟩

end Square

namespace RightPasting
open Square Crossing
variable {X Y Z A : B} (S : Algebra G A) (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Compositor for the double right tensoring. -/
def twice :
    G.R (G.R (f ≫ g) A) A ≅ G.R (G.R f A) A ≫ G.R (G.R g A) A :=
  (G.tensoringRight A).map₂Iso ((G.tensoringRight A).mapComp f g) ≪≫
    (G.tensoringRight A).mapComp (G.R f A) (G.R g A)

theorem twice_id : IsIdentity (twice (G := G) (A := A) f g) :=
  ((Square.comp_id _).map (G.tensoringRight A).toPseudofunctor).trans (Square.comp_id _)

/-- The multiplication slide factors into a strict change of boundary and a slot slide. -/
theorem acrossLast_eq :
    (acrossLast S f).symm =
      paste (eqToIso (G.map_assoc f (𝟙 A) (𝟙 A))) (Pasting.slot₂ G f S.id.mul).symm :=
  Square.front (u := eqToIso (G.map_assoc f (𝟙 A) (𝟙 A)))
    (v := (Pasting.slot₂ G f S.id.mul).symm) (a := Category.assoc ..)
    (d := by rw [← Category.assoc, G.map_assoc, Category.assoc]) (.transport _)

theorem acrossLast_stack :
    (acrossLast S (f ≫ g)).symm =
      Square.change (stack (acrossLast S f).symm (acrossLast S g).symm)
        (twice f g) ((G.tensoringRight A).mapComp f g) := by
  rw [acrossLast_eq, acrossLast_eq, acrossLast_eq]
  have e : IsIdentity S.id.mul := .transport _
  have a : eqToIso (G.map_assoc (f ≫ g) (𝟙 A) (𝟙 A)) =
      Square.change (stack (eqToIso (G.map_assoc f (𝟙 A) (𝟙 A)))
        (eqToIso (G.map_assoc g (𝟙 A) (𝟙 A)))) (twice f g)
          (onWire (G := G) f g (G.map_id_id A A)) :=
    IsIdentity.unique (.transport _)
      (change_identity (stack_identity (.transport _) (.transport _)) (twice_id f g)
        (onWire_id f g _))
  have d : onWire (G := G) f g (rfl : 𝟙 A = 𝟙 A) =
      (G.tensoringRight A).mapComp f g :=
    IsIdentity.unique (onWire_id f g _) (Square.comp_id _)
  erw [slot₂_stack e (G.map_id_id A A) rfl f g, a, paste_change, Square.interchange, d]

/-- The unit slide factors into the strict unitor and a slot slide. -/
theorem acrossUnit_eq :
    (Pasting.acrossRight G S.id.one f).symm =
      paste (eqToIso (G.right_inv f))
        (Pasting.slot₂ G f (S.id.one ≪≫ eqToIso (Category.id_comp S.one).symm)).symm :=
  Square.front (u := eqToIso (G.right_inv f))
    (v := (Pasting.slot₂ G f (S.id.one ≪≫ eqToIso (Category.id_comp S.one).symm)).symm)
    (a := Category.assoc ..) (d := by rw [← Category.assoc, G.right_inv, Category.assoc])
    (.transport _)

theorem acrossUnit_stack :
    (Pasting.acrossRight G S.id.one (f ≫ g)).symm =
      Square.change (stack (Pasting.acrossRight G S.id.one f).symm
        (Pasting.acrossRight G S.id.one g).symm)
        (Iso.refl (f ≫ g)) ((G.tensoringRight A).mapComp f g) := by
  rw [acrossUnit_eq, acrossUnit_eq, acrossUnit_eq]
  have e : IsIdentity (S.id.one ≪≫ eqToIso (Category.id_comp S.one).symm) :=
    (IsIdentity.transport _).trans (.transport _)
  have a : eqToIso (G.right_inv (f ≫ g)) =
      Square.change (stack (eqToIso (G.right_inv f)) (eqToIso (G.right_inv g)))
        (Iso.refl _) (onWire (G := G) f g (rfl : 𝟙 G.unit = 𝟙 G.unit)) :=
    IsIdentity.unique (.transport _)
      (change_identity (stack_identity (.transport _) (.transport _)) ⟨rfl, rfl⟩
        (onWire_id f g _))
  have d : onWire (G := G) f g (rfl : 𝟙 A = 𝟙 A) =
      (G.tensoringRight A).mapComp f g :=
    IsIdentity.unique (onWire_id f g _) (Square.comp_id _)
  erw [slot₂_stack e rfl rfl f g, a, paste_change, Square.interchange, d]

end RightPasting
end CatLib.TwoCategory.Gray
