/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:55:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutCoherence

/-! # Moving an outgoing strand into the positive output word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

variable {r}

def slide (X Y Z : C) : (X ⊗ Y) ⊗ Z ⟶ Y ⊗ (X ⊗ Z) :=
  (β_ Y X).inv ▷ Z ≫ (α_ Y X Z).hom

theorem slide_natural (X Y : C) (f : D ⟶ E) :
    (X ⊗ Y) ◁ f ≫ slide X Y E = slide X Y D ≫ Y ◁ X ◁ f := by
  unfold slide
  rw [whisker_exchange_assoc]
  monoidal

def Family.outgoing (P : Family r Y) (A : Word C) : Family r (A.obj ⊗ Y) where
  holds U V f := P.holds U (.pair A V) (f ≫ slide A.obj Y V.obj)
  pre he hf := by rw [Category.assoc]; exact P.pre he hf
  post {U V W f e} hf he := by
    have h := P.post hf ((Framed.refl r A).tensor he)
    rw [tensorIso_hom,Iso.refl_hom,id_tensorHom] at h
    rwa [Category.assoc,slide_natural,← Category.assoc]
  scale hc hf := by rw [Linear.smul_comp]; exact P.scale hc hf
  add {U V f} W hf := by
    have h := P.post (P.add W hf) (Framed.assoc r A V W)
    convert h using 1
    dsimp only [slide,Word.obj]
    monoidal
  loop {U V W f} hf := by
    have h := P.loop (P.post hf (Framed.assoc r A V W).symm)
    rw [← close_post]
    convert h using 2
    dsimp only [slide,Word.obj,Iso.symm_hom]
    monoidal

def Operator.output (r : RibbonStructure C) (A : Word C) : Operator r A.obj where
  act ⦃_⦄ P := P.outgoing A
  map {D E P Q f} h := by
    intro U V u hu
    change Q.holds U (.pair A V) ((u ≫ (A.obj ◁ f) ▷ V.obj) ≫ slide A.obj E V.obj)
    have h' := h (show P.holds U (.pair A V) (u ≫ slide A.obj D V.obj) from hu)
    convert h' using 1
    dsimp only [slide,Word.obj]
    rw [Category.assoc,← Category.assoc ((A.obj ◁ f) ▷ _),← comp_whiskerRight,
      braiding_inv_naturality_right]
    monoidal

abbrev Operator.positive (r : RibbonStructure C) (X : C) := Operator.output r (.atom X)

theorem output_good {e : U.obj ≅ V.obj} (h : Framed r U V e) :
    Operator.Good (Operator.output r U) (Operator.output r V) e.hom := by
  intro D P W A u hu
  change P.holds W (V.pair A) ((u ≫ e.hom ▷ D ▷ A.obj) ≫ slide V.obj D A.obj)
  have h' := P.post (show P.holds W (U.pair A) (u ≫ slide U.obj D A.obj) from hu)
    (h.tensor (Framed.refl r A))
  convert h' using 1
  dsimp only [slide,Word.obj,tensorIso_hom,Iso.refl_hom]
  rw [Category.assoc,← Category.assoc (e.hom ▷ D ▷ _),← comp_whiskerRight,
    braiding_inv_naturality_left,tensorHom_id]
  monoidal

end CatLib.Frobenius.Alexander
