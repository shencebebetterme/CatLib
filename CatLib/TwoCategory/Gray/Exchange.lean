/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:06:15 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Actions
public import CatLib.TwoCategory.MapStrongTrans
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # The two strong transformations of a Gray interchanger

A 1-cell in one factor of a product bicategory defines a transformation
between the inclusions of the other factor. Postcomposition with the
tensor pseudofunctor gives the two naturality laws of the interchanger.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory Bicategory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B : Type*} [Bicategory B] {X X' Y Y' : B}

/-- The unitor square in the product bicategory, shared with the mate calculation. -/
def exchangeProd (f : X ⟶ X') (g : Y ⟶ Y') :
    (sectL B Y).map f ≫ (sectR X' B).map g ≅
      (sectR X B).map g ≫ (sectL B Y').map f :=
  Iso.prod ((ρ_ f) ≪≫ (λ_ f).symm) ((λ_ g) ≪≫ (ρ_ g).symm)

/-- Vary the first object in the inclusion of the second factor. -/
def moveFirst (f : X ⟶ X') : Pseudofunctor.StrongTrans
    (sectR X B).toPseudofunctor (sectR X' B).toPseudofunctor where
  app Y := (sectL B Y).map f
  naturality g := (exchangeProd f g).symm
  naturality_naturality α := by
    apply _root_.Prod.ext <;> simp [exchangeProd, sectL, sectR] <;> bicategory
  naturality_id Y := by
    apply _root_.Prod.ext <;> simp [exchangeProd, sectL, sectR] <;> bicategory
  naturality_comp g h := by
    apply _root_.Prod.ext <;> simp [exchangeProd, sectL, sectR] <;> bicategory

/-- Vary the second object in the inclusion of the first factor. -/
def moveSecond (g : Y ⟶ Y') : Pseudofunctor.StrongTrans
    (sectL B Y).toPseudofunctor (sectL B Y').toPseudofunctor where
  app X := (sectR X B).map g
  naturality f := exchangeProd f g
  naturality_naturality α := by
    apply _root_.Prod.ext <;> simp [exchangeProd, sectL, sectR] <;> bicategory
  naturality_id X := by
    apply _root_.Prod.ext <;> simp [exchangeProd, sectL, sectR] <;> bicategory
  naturality_comp f h := by
    apply _root_.Prod.ext <;> simp [exchangeProd, sectL, sectR] <;> bicategory

variable [Strict B]

theorem exchangeProd_identity (f : X ⟶ X') (g : Y ⟶ Y') : IsIdentity (exchangeProd f g) := by
  unfold exchangeProd
  rw [Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  exact IsIdentity.prod
    (IsIdentity.trans ⟨Strict.comp_id f,rfl⟩ ⟨(Strict.id_comp f).symm,rfl⟩)
    (IsIdentity.trans ⟨Strict.id_comp g,rfl⟩ ⟨(Strict.comp_id g).symm,rfl⟩)

namespace MonoidStructure
variable (G : MonoidStructure B)

/-- Naturality in the second variable. -/
def firstExchange (f : X ⟶ X') : Pseudofunctor.StrongTrans
    (G.tensoringLeft X).toPseudofunctor (G.tensoringLeft X').toPseudofunctor :=
  mapStrongTrans G.tensor (moveFirst f)

/-- Naturality in the first variable. -/
def secondExchange (g : Y ⟶ Y') : Pseudofunctor.StrongTrans
    (G.tensoringRight Y).toPseudofunctor (G.tensoringRight Y').toPseudofunctor :=
  mapStrongTrans G.tensor (moveSecond g)

theorem firstExchange_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (G.firstExchange f).naturality g = (G.interchanger f g).symm := by
  apply Iso.ext
  simp only [firstExchange, mapStrongTrans, moveFirst, interchanger,
    (exchangeProd_identity f g).choose_spec, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, eqToIso.inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_eqToHom, Category.assoc]
  rfl

theorem secondExchange_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (G.secondExchange g).naturality f = G.interchanger f g := by
  apply Iso.ext
  simp only [secondExchange, mapStrongTrans, moveSecond, interchanger,
    (exchangeProd_identity f g).choose_spec, Iso.trans_hom, Iso.symm_hom,
    eqToIso.hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_eqToHom]
  rfl

end MonoidStructure
end CatLib.TwoCategory.Gray
