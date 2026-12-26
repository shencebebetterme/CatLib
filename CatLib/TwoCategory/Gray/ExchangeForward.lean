/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:24:44 +08:00
-/
module

public import CatLib.TwoCategory.Gray.ExchangeLaws
public import CatLib.TwoCategory.Gray.ExchangeTensor

/-! # Gray exchange with the first strand first

The classification of multifusion 2-categories uses the forward interchanger.
Taking inverses commutes with transport across the strict associativity law.
-/

public section
namespace CatLib.TwoCategory.Gray.MonoidStructure
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)
    {A A' A'' X X' X'' Y Y' : B}

theorem exchange_comp_left (f : A ⟶ A') (f' : A' ⟶ A'') (g : X ⟶ X') :
    (G.interchanger (f ≫ f') g).hom =
      eqToHom (congrArg (· ≫ G.L A'' g) (G.R_comp f f' X)) ≫ (α_ _ _ _).hom ≫
        (G.R f X ◁ (G.interchanger f' g).hom) ≫ (α_ _ _ _).inv ≫
        ((G.interchanger f g).hom ▷ G.R f' X') ≫ (α_ _ _ _).hom ≫
        eqToHom (congrArg (G.L A g ≫ ·) (G.R_comp f f' X').symm) := by
  have h := Pseudofunctor.StrongTrans.naturality_comp_hom (G.secondExchange g) f f'
  rw [G.secondExchange_naturality, G.secondExchange_naturality, G.secondExchange_naturality,
    (G.tensoringRight X').mapComp_eq_eqToIso, (G.tensoringRight X).mapComp_eq_eqToIso] at h
  simpa only [eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight] using! h

theorem exchange_comp_right (f : A ⟶ A') (g : X ⟶ X') (g' : X' ⟶ X'') :
    (G.interchanger f (g ≫ g')).hom =
      eqToHom (congrArg (G.R f X ≫ ·) (G.L_comp A' g g')) ≫ (α_ _ _ _).inv ≫
        ((G.interchanger f g).hom ▷ G.L A' g') ≫ (α_ _ _ _).hom ≫
        (G.L A g ◁ (G.interchanger f g').hom) ≫ (α_ _ _ _).inv ≫
        eqToHom (congrArg (· ≫ G.R f X'') (G.L_comp A g g').symm) := by
  have h := Pseudofunctor.StrongTrans.naturality_comp_inv (G.firstExchange f) g g'
  rw [G.firstExchange_naturality, G.firstExchange_naturality, G.firstExchange_naturality,
    (G.tensoringLeft A).mapComp_eq_eqToIso, (G.tensoringLeft A').mapComp_eq_eqToIso] at h
  simpa only [Iso.symm_inv, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight]
    using! h

theorem exchange_natural_left {f f' : A ⟶ A'} (α : f ⟶ f') (g : X ⟶ X') :
    (G.rightAction X A A').map α ▷ G.L A' g ≫ (G.interchanger f' g).hom =
      (G.interchanger f g).hom ≫ G.L A g ◁ (G.rightAction X' A A').map α := by
  have h := (G.secondExchange g).naturality_naturality α
  rw [G.secondExchange_naturality, G.secondExchange_naturality] at h
  exact h

theorem exchange_natural_right (f : A ⟶ A') {g g' : X ⟶ X'} (β : g ⟶ g') :
    G.R f X ◁ (G.leftAction A' X X').map β ≫ (G.interchanger f g').hom =
      (G.interchanger f g).hom ≫ (G.leftAction A X X').map β ▷ G.R f X' := by
  have h := G.interchanger_naturality_right f β
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq] at h
  exact h.symm

private theorem paste {f : A ⟶ X} {g : X ⟶ Y} {f' : A' ⟶ X'} {g' : X' ⟶ Y'}
    {a : A ⟶ A'} {x : X ⟶ X'} {y : Y ⟶ Y'}
    (l : f ≫ x = a ≫ f') (r : g ≫ y = x ≫ g') :
    (f ≫ g) ≫ y = a ≫ f' ≫ g' := by
  rw [Strict.assoc, r, ← Strict.assoc, l, Strict.assoc]

private theorem forward {f g : A ⟶ X} {f' g' : A' ⟶ X'} (a : A = A') (x : X = X')
    (e : f ≅ g) (d : f' ≅ g') (h : HEq e.inv d.inv)
    (p : f ≫ eqToHom x = eqToHom a ≫ f') (q : g ≫ eqToHom x = eqToHom a ≫ g') :
    HEq e.hom d.hom := by
  subst a
  subst x
  simp only [eqToHom_refl, Strict.comp_id, Strict.id_comp] at p q
  subst f'
  subst g'
  exact heq_of_eq (congrArg Iso.hom (Iso.ext_inv (eq_of_heq h)))

theorem exchange_tensorLeft (A : B) (f : X ⟶ X') (g : Y ⟶ Y') :
    HEq ((G.leftAction A (G.obj X Y) (G.obj X' Y')).map (G.interchanger f g).hom)
      (G.interchanger (G.L A f) g).hom := by
  symm
  apply forward (G.assoc_obj A X Y) (G.assoc_obj A X' Y') _
    ((G.leftAction A _ _).mapIso (G.interchanger f g)) (G.interchanger_tensorLeft A f g)
  · exact (paste (G.RL A f Y) (G.LL A X' g)).trans
      (congrArg (_ ≫ ·) (G.L_comp A _ _).symm)
  · exact (paste (G.LL A X g) (G.RL A f Y')).trans
      (congrArg (_ ≫ ·) (G.L_comp A _ _).symm)

theorem exchange_middle (X : B) (f : A ⟶ A') (g : Y ⟶ Y') :
    HEq (G.interchanger (G.R f X) g).hom (G.interchanger f (G.L X g)).hom := by
  exact forward (G.assoc_obj A X Y) (G.assoc_obj A' X Y') _ _
    (G.interchanger_tensorRight_tensorLeft X f g)
    (paste (G.RR f X Y) (G.LL A' X g)) (paste (G.LL A X g) (G.RR f X Y'))

theorem exchange_tensorRight (Y : B) (f : A ⟶ A') (g : X ⟶ X') :
    HEq ((G.rightAction Y (G.obj A X) (G.obj A' X')).map (G.interchanger f g).hom)
      (G.interchanger f (G.R g Y)).hom := by
  apply forward (G.assoc_obj A X Y) (G.assoc_obj A' X' Y)
    ((G.rightAction Y _ _).mapIso (G.interchanger f g)) _ (G.interchanger_tensorRight Y f g).symm
  · exact (congrArg (· ≫ _) (G.R_comp _ _ Y)).trans (paste (G.RR f X Y) (G.RL A' g Y))
  · exact (congrArg (· ≫ _) (G.R_comp _ _ Y)).trans (paste (G.RL A g Y) (G.RR f X' Y))

end CatLib.TwoCategory.Gray.MonoidStructure
