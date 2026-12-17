/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:54:46 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMate
public import CatLib.TwoCategory.StateSum.Pivotal.MateWhisker

/-! # Reversal of products by the object mate

Move the last cap across the second strand and exchange disjoint strands.
The result is the comparison `(f ≫ g)# ≅ g# ≫ f#`.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {X A Y D Z E : B} (d : G.DualPair X A) (e : G.DualPair Y D) (j : G.DualPair Z E)
    {g : Y ⟶ Z} {q : E ⟶ D}

namespace ObjectMate

/-- Put a fixed cap comparison on the second strand of a composite. -/
def slide (h : G.L Y q ≫ e.ev ≅ G.R g E ≫ j.ev) (f : X ⟶ Y) :
    G.R (f ≫ g) E ≫ j.ev ≅ G.L X q ≫ G.R f D ≫ e.ev :=
  ((rightTensor G E).mapComp f g ▷ᵢ j.ev) ≪≫
    (α_ (G.R f E) (G.R g E) j.ev) ≪≫
    (G.R f E ◁ᵢ h.symm) ≪≫ (α_ (G.R f E) (G.L Y q) e.ev).symm ≪≫
    (G.interchanger f q ▷ᵢ e.ev) ≪≫ α_ (G.L X q) (G.R f D) e.ev

end ObjectMate

/-- Reverse the order of the factors under the object mate. -/
def objectMate_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (objectMate d j).obj (f ≫ g) ≅ (objectMate e j).obj g ≫ (objectMate d e).obj f :=
  (uncap d E).mapIso (ObjectMate.slide e j ((objectMate_ev e j).app g) f) ≪≫
    (uncap_precomp d ((objectMate e j).obj g)).app (G.R f D ≫ e.ev)

end CatLib.TwoCategory.StateSum
