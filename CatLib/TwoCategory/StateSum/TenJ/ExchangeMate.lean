/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:14:04 +08:00
-/
module

public import CatLib.TwoCategory.Fusion
public import CatLib.TwoCategory.Gray.Exchange
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Mating the Gray interchanger

In Douglas–Reutter, Figure 13, bending one strand through an exchange
turns its crossing into the inverse crossing with the adjoint strand.
We first transport a mate equation through a pseudofunctor, then apply
it to the tensor pseudofunctor on the product bicategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory Bicategory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section
variable {B D : Type*} [Bicategory B] [Bicategory D]
    {a b c d : B} {l : a ⟶ c} {r : c ⟶ a} {l' : b ⟶ d} {r' : d ⟶ b}
    {u : a ⟶ b} {v : c ⟶ d}

/-- Pseudofunctors carry mates to mates, with compositors on both sides. -/
theorem map_mate (F : B ⥤ᵖ D) (p : l ⊣ r) (q : l' ⊣ r')
    (s : u ≫ l' ⟶ l ≫ v) (t : r ≫ u ⟶ v ≫ r') (h : mateEquiv p q s = t) :
    mateEquiv (F.mapAdjunction p) (F.mapAdjunction q)
        ((F.mapComp u l').inv ≫ F.map₂ s ≫ (F.mapComp l v).hom) =
      (F.mapComp r u).inv ≫ F.map₂ t ≫ (F.mapComp v r').hom := by
  rw [mateEquiv_eq_iff, Bicategory.Adjunction.homEquiv₁_symm_apply,
    Bicategory.Adjunction.homEquiv₂_apply] at h ⊢
  have e := congrArg (fun z => F.map₂ z ≫ (F.mapComp l (v ≫ r')).hom ≫
    F.map l ◁ (F.mapComp v r').hom) h
  simpa [F.map₂_iso_inv] using e

end

variable {B : Type*} [Bicategory B] {X X' Y Y' : B} (f : X ⟶ X') {g : Y ⟶ Y'} {r : Y' ⟶ Y}

private theorem mate_swap (h : g ⊣ r) :
    mateEquiv ((sectR X B).toPseudofunctor.mapAdjunction h)
      ((sectR X' B).toPseudofunctor.mapAdjunction h) (exchangeProd f g).hom =
      (exchangeProd f r).inv := by
  rw [mateEquiv_eq_iff, Bicategory.Adjunction.homEquiv₁_symm_apply,
    Bicategory.Adjunction.homEquiv₂_apply]
  apply _root_.Prod.ext <;> simp [exchangeProd] <;> bicategory

private theorem mapped_comp_adjunction {C D : Type*} [Bicategory C] [Bicategory D]
    (P : B ⥤ᵖ C) (Q : C ⥤ᵖ D) (h : g ⊣ r) :
    Q.mapAdjunction (P.mapAdjunction h) = (P.comp Q).mapAdjunction h := by
  ext <;> simp [Pseudofunctor.comp] <;> rfl

variable [Strict B]

/-- Bending the second strand of the Gray interchanger through `g ⊣ r`
gives the inverse interchanger on `r`. -/
theorem MonoidStructure.mate_interchanger (G : MonoidStructure B) (h : g ⊣ r) :
    mateEquiv ((leftTensor G X).mapAdjunction h) ((leftTensor G X').mapAdjunction h)
      (G.interchanger f g).hom = (G.interchanger f r).inv := by
  have m := map_mate G.tensor _ _ _ _ (mate_swap f h)
  rw [mapped_comp_adjunction, mapped_comp_adjunction] at m
  rw [← G.secondExchange_naturality, ← G.secondExchange_naturality]
  simpa only [MonoidStructure.secondExchange, mapStrongTrans, moveSecond, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Category.assoc] using! m

end CatLib.TwoCategory.Gray
