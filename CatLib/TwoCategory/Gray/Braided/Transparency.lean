/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:13:35 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Symmetry

/-! # Coherently transparent objects

Fix the first input of a double crossing. A contraction must be natural
in the other object and must respect its products. These requirements
are meaningful even when no global syllepsis exists.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  (b : Braiding G) (X : B)

/-- A family of pointwise contractions of the monodromy of X. -/
abbrev Contractions :=
  ∀ Y : B, b.braid.atPair X Y ≫ b.braid.atPair Y X ≅ 𝟙 (G.obj X Y)

namespace Contractions
open Crossing Crossing.Cancellation
variable {b X} (k : Contractions b X)

/-- Cancel the inner and then the outer crossing. -/
def expanded (Y Z : B) :
    b.braid.expandR X Y Z ≫ b.braid.expandS Y Z X ≅ 𝟙 (G.obj X (G.obj Y Z)) :=
  rebase (nested (G.assoc_obj Y X Z)
    (eqToIso (G.R_comp _ _ Z).symm ≪≫ (G.tensoringRight Z).map₂Iso (k Y) ≪≫
      (G.tensoringRight Z).mapId _)
    (eqToIso (G.L_comp Y _ _).symm ≪≫ (G.tensoringLeft Y).map₂Iso (k Z) ≪≫
      (G.tensoringLeft Y).mapId _))
    (G.assoc_obj X Y Z) (G.assoc_obj X Y Z) (by unfold expandR expandS; align_wires)
    (wire_id (G.assoc_obj X Y Z))

/-- First split the crossing through a tensor product, then cancel. -/
def split (Y Z : B) :
    b.braid.atPair X (G.obj Y Z) ≫ b.braid.atPair (G.obj Y Z) X ≅ 𝟙 (G.obj X (G.obj Y Z)) :=
  whiskerRightIso (b.hex.R X Y Z) _ ≪≫ whiskerLeftIso _ (b.hex.S Y Z X) ≪≫ k.expanded Y Z

end Contractions

/-- Transparency with the contraction as part of the data. -/
structure Transparency where
  cell : Contractions b X
  natural {Y Y' : B} (g : Y ⟶ Y') :
    whiskerLeftIso (G.map (𝟙 X) g) (cell Y') ≪≫ ρ_ _ ≪≫ (λ_ _).symm =
      Crossing.paste (b.braid.slide (𝟙 X) g) (b.braid.slide g (𝟙 X)) ≪≫
        whiskerRightIso (cell Y) (G.map (𝟙 X) g)
  tensor (Y Z : B) : cell (G.obj Y Z) = cell.split Y Z

/-- A syllepsis makes every object coherently transparent. -/
def Syllepsis.transparent {b : Braiding G} (s : Syllepsis b) (X : B) : Transparency b X where
  cell := s.contraction.cell X
  natural := s.contraction.natural (𝟙 X)
  tensor := s.right X

end CatLib.TwoCategory.Gray
