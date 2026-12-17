/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:48:24 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMateBasic

/-! # Sliding a precomposition past an object bend

The comparison used to compose right object mates in Douglas–Reutter,
Proposition 2.2.9. Its component is the Gray interchange of the cup
with the precomposing strand, together with reassociation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X A C D : B}

/-- The initial leg of the object bend `D ⟶ A ⊗ (X ⊗ D)`. -/
abbrev uncapLeg (d : G.DualPair X A) (D : B) :=
  eqToHom (G.left_obj D).symm ≫ G.R d.coev D ≫ G.α A X D

/-- Moving `g` across the inserted cup uses the Gray interchanger. -/
def uncapLeg_slide (d : G.DualPair X A) (g : D ⟶ C) :
    uncapLeg d D ≫ G.L A (G.L X g) ≅ g ≫ uncapLeg d C := by
  refine eqToIso (show _ = eqToHom (G.left_obj D).symm ≫
      (G.R d.coev D ≫ G.L (G.obj A X) g) ≫ G.α A X C from ?_) ≪≫
    (eqToHom (G.left_obj D).symm ◁ᵢ (G.interchanger d.coev g ▷ᵢ G.α A X C)) ≪≫ eqToIso ?_
  · simp only [uncapLeg, Category.assoc, ← G.LL]
  · simp only [uncapLeg, Category.assoc]
    rw [reassoc_of% (left_inv G g)]

/-- Comparison of a pseudofunctor with precomposition by `j`. -/
def Uncap.mapPrecomp {U V W : B} (T : B ⥤ᵖ B) (j : U ⟶ V) :
    precomp W j ⋙ T.mapFunctor U W ≅ T.mapFunctor V W ⋙ precomp (T.obj W) (T.map j) :=
  NatIso.ofComponents (fun t => T.mapComp j t) (by
    intro t u v
    change T.map₂ (j ◁ v) ≫ _ = _ ≫ T.map j ◁ T.map₂ v
    rw [Pseudofunctor.map₂_whisker_left]
    simp)

/-- Paste a square and transport its right boundary by `t ≫ r`. -/
def Uncap.pasteSquare {U V W : B} (l : D ⟶ U) (j : U ⟶ V) (g : D ⟶ C)
    (m : C ⟶ V) (r : W ⟶ A) (s : l ≫ j ≅ g ≫ m) :
    precomp W j ⋙ postcomp U r ⋙ precomp A l ≅
      (postcomp V r ⋙ precomp A m) ⋙ precomp A g :=
  NatIso.ofComponents (fun t =>
    (l ◁ᵢ (α_ j t r)) ≪≫ (α_ l j _).symm ≪≫ (s ▷ᵢ (t ≫ r)) ≪≫ α_ g m _) (by
    intro t u v
    change l ◁ ((j ◁ v) ▷ r) ≫ _ = _ ≫ g ◁ m ◁ (v ▷ r)
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc
      _ = l ◁ (α_ j t r).hom ≫ (α_ l j _).inv ≫
          ((l ≫ j) ◁ (v ▷ r) ≫ s.hom ▷ _) ≫ (α_ g m _).hom := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory)

/-- Bending after precomposition by `X ⊗ g` is naturally isomorphic
to bending first and precomposing by `g`. -/
def uncap_precomp (d : G.DualPair X A) (g : D ⟶ C) :
    precomp G.unit (G.L X g) ⋙ uncap d D ≅ uncap d C ⋙ precomp A g :=
  Functor.isoWhiskerRight (Uncap.mapPrecomp (W := G.unit) (leftTensor G A) (G.L X g))
    (postcomp _ (eqToHom (G.right_obj A)) ⋙ precomp _ (uncapLeg d D)) ≪≫
  Functor.isoWhiskerLeft ((leftTensor G A).mapFunctor (G.obj X C) G.unit)
    (Uncap.pasteSquare (uncapLeg d D) (G.L A (G.L X g)) g (uncapLeg d C)
      (eqToHom (G.right_obj A)) (uncapLeg_slide d g))

end CatLib.TwoCategory.StateSum
