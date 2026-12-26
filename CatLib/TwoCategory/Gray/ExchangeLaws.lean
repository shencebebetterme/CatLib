/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:07:44 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Exchange
public import CatLib.TwoCategory.Gray.PartialTensor

/-! # Unit, composition and naturality for the Gray interchanger

The orientation here takes the second strand first, as in the ordered
simplices of the Douglas–Reutter state sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.MonoidStructure
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)
    {A A' A'' X X' X'' : B}

theorem interchanger_id_left (A : B) (g : X ⟶ X') :
    (G.interchanger (𝟙 A) g).inv = eqToHom (by
      rw [G.map_id_id, G.map_id_id, Strict.comp_id, Strict.id_comp]) := by
  simp only [interchanger, Iso.trans_inv, Iso.symm_inv, eqToIso.inv,
    (G.cubical.fst (𝟙 X) (𝟙 A) g).choose_spec,
    (G.cubical.fst g (𝟙 A) (𝟙 X')).choose_spec, eqToIso.hom, eqToHom_trans]

theorem interchanger_id_right (f : A ⟶ A') (X : B) :
    (G.interchanger f (𝟙 X)).inv = eqToHom (by
      rw [G.map_id_id, G.map_id_id, Strict.id_comp, Strict.comp_id]) := by
  simp only [interchanger, Iso.trans_inv, Iso.symm_inv, eqToIso.inv,
    (G.cubical.snd f (𝟙 X) (𝟙 A')).choose_spec,
    (G.cubical.snd (𝟙 A) (𝟙 X) f).choose_spec, eqToIso.hom, eqToHom_trans]

theorem interchanger_comp_left (f : A ⟶ A') (f' : A' ⟶ A'') (g : X ⟶ X') :
    (G.interchanger (f ≫ f') g).inv = eqToHom (congrArg (G.L A g ≫ ·) (G.R_comp f f' X')) ≫ (α_ _ _ _).inv ≫
      ((G.interchanger f g).inv ▷ G.R f' X') ≫ (α_ _ _ _).hom ≫
      (G.R f X ◁ (G.interchanger f' g).inv) ≫ (α_ _ _ _).inv ≫ eqToHom (congrArg (· ≫ G.L A'' g) (G.R_comp f f' X).symm) := by
  have h := Pseudofunctor.StrongTrans.naturality_comp_inv (G.secondExchange g) f f'
  rw [G.secondExchange_naturality, G.secondExchange_naturality, G.secondExchange_naturality,
    (G.tensoringRight X').mapComp_eq_eqToIso, (G.tensoringRight X).mapComp_eq_eqToIso] at h
  simpa only [eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight] using! h

theorem interchanger_comp_right (f : A ⟶ A') (g : X ⟶ X') (g' : X' ⟶ X'') :
    (G.interchanger f (g ≫ g')).inv = eqToHom (congrArg (· ≫ G.R f X'') (G.L_comp A g g')) ≫ (α_ _ _ _).hom ≫
      (G.L A g ◁ (G.interchanger f g').inv) ≫ (α_ _ _ _).inv ≫
      ((G.interchanger f g).inv ▷ G.L A' g') ≫ (α_ _ _ _).hom ≫ eqToHom (congrArg (G.R f X ≫ ·) (G.L_comp A' g g').symm) := by
  have h := Pseudofunctor.StrongTrans.naturality_comp_hom (G.firstExchange f) g g'
  rw [G.firstExchange_naturality, G.firstExchange_naturality, G.firstExchange_naturality,
    (G.tensoringLeft A).mapComp_eq_eqToIso, (G.tensoringLeft A').mapComp_eq_eqToIso] at h
  simpa only [eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight] using! h

theorem interchanger_naturality_left {f f' : A ⟶ A'} (α : f ⟶ f') (g : X ⟶ X') :
    G.L A g ◁ (G.rightAction X' A A').map α ≫ (G.interchanger f' g).inv =
      (G.interchanger f g).inv ≫ (G.rightAction X A A').map α ▷ G.L A' g := by
  have h := (G.secondExchange g).naturality_naturality α
  rw [G.secondExchange_naturality, G.secondExchange_naturality] at h
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact h.symm

theorem interchanger_naturality_right (f : A ⟶ A') {g g' : X ⟶ X'} (β : g ⟶ g') :
    (G.leftAction A X X').map β ▷ G.R f X' ≫ (G.interchanger f g').inv =
      (G.interchanger f g).inv ≫ G.R f X ◁ (G.leftAction A' X X').map β := by
  have h := (G.firstExchange f).naturality_naturality β
  rw [G.firstExchange_naturality, G.firstExchange_naturality] at h
  exact h

end CatLib.TwoCategory.Gray.MonoidStructure
