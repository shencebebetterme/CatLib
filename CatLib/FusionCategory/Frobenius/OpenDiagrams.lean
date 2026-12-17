/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:53:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TracedBraids

/-! # Families of open diagrams

At a cut there are two positive words and an unprocessed boundary Y.
The family specifies which maps U → Y ⊗ V are admitted. A framed
braid may enter on either word, and a strand can be added or closed
on their common right side.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z : C} {U V W : Word C}

structure Family (Y : C) where
  holds : ∀ U V : Word C, (U.obj ⟶ Y ⊗ V.obj) → Prop
  pre {W U V : Word C} {f} {e : W.obj ≅ U.obj} :
    Framed r W U e → holds U V f → holds W V (e.hom ≫ f)
  post {U V W : Word C} {f} {e : V.obj ≅ W.obj} :
    holds U V f → Framed r V W e → holds U W (f ≫ Y ◁ e.hom)
  scale {U V : Word C} {f} {c : ℂ} :
    IsIntegral ℤ c → holds U V f → holds U V (c • f)
  add {U V : Word C} {f} (W : Word C) :
    holds U V f → holds (.pair U W) (.pair V W) (f ▷ W.obj ≫ (α_ _ _ _).hom)
  loop {U V W : Word C} {f} :
    holds (.pair U W) (.pair V W) f → holds U V (close r (f ≫ (α_ _ _ _).inv))

namespace Family
variable {r}

def Maps (P : Family r X) (Q : Family r Y) (g : X ⟶ Y) :=
  ∀ ⦃U V : Word C⦄ ⦃f⦄, P.holds U V f → Q.holds U V (f ≫ g ▷ V.obj)

theorem maps_id (P : Family r X) : P.Maps P (𝟙 _) := by
  intro U V f h
  simpa using h

theorem Maps.comp {P : Family r X} {Q : Family r Y} {R : Family r Z}
    {g : X ⟶ Y} {k : Y ⟶ Z} (h : P.Maps Q g) (l : Q.Maps R k) :
    P.Maps R (g ≫ k) := by
  intro U V f hf
  rw [comp_whiskerRight,← Category.assoc]
  exact l (h hf)

def pull (Q : Family r Y) (g : X ⟶ Y) : Family r X where
  holds U V f := Q.holds U V (f ≫ g ▷ V.obj)
  pre he hf := by rw [Category.assoc]; exact Q.pre he hf
  post hf he := by rw [Category.assoc,whisker_exchange,← Category.assoc]; exact Q.post hf he
  scale hc hf := by rw [Linear.smul_comp]; exact Q.scale hc hf
  add {U V f} W hf := by
    have hh := Q.add W hf
    convert hh using 1
    monoidal
  loop {U V W f} hf := by
    have h := Q.loop hf
    rw [← close_post]
    convert h using 2
    dsimp only [Word.obj]
    monoidal

theorem pull_maps (Q : Family r Y) (g : X ⟶ Y) : (Q.pull g).Maps Q g := fun ⦃_ _ _⦄ h => h

theorem maps_pull (Q : Family r Y) (g : X ≅ Y) : Q.Maps (Q.pull g.hom) g.inv := by
  intro U V f h
  change Q.holds U V ((f ≫ g.inv ▷ V.obj) ≫ g.hom ▷ V.obj)
  rwa [Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,Category.comp_id]

end Family

end CatLib.Frobenius.Alexander
