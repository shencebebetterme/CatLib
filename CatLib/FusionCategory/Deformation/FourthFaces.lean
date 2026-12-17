/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FourthCocycle
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The fourth cocycle equation in coordinates adapted to averaging -/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.PentagonFamily
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] (p : PentagonFamily C)

set_option maxHeartbeats 1500000 in
/-- The six faces can be transported to a common target with the final factor
outside all parentheses. This identifies face four with the shifted family. -/
theorem exposed_faces (h : p.Closed) (W X Y Z T : C) :
    ((α_ ((W ⊗ X) ⊗ Y) Z T).hom ≫ p.exposed W X Y (Z ⊗ T) ≫
      (α_ (W ⊗ (X ⊗ Y)) Z T).inv) ≫
        ((α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom) ▷ T +
    ((α_ W X Y).hom ▷ Z) ▷ T ≫ p.exposed W (X ⊗ Y) Z T ≫ (W ◁ (α_ X Y Z).hom) ▷ T +
    ((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom) ▷ T ≫
      (α_ W ((X ⊗ Y) ⊗ Z) T).hom ≫ W ◁ p.exposed X Y Z T ≫
      (α_ W (X ⊗ (Y ⊗ Z)) T).inv =
    p W X Y Z ▷ T +
    p.exposed (W ⊗ X) Y Z T ≫ (α_ W X (Y ⊗ Z)).hom ▷ T +
    (α_ (W ⊗ X) Y Z).hom ▷ T ≫ p.exposed W X (Y ⊗ Z) T := by
  apply (cancel_mono ((α_ W (X ⊗ (Y ⊗ Z)) T).hom ≫
      W ◁ (α_ X (Y ⊗ Z) T).hom ≫ W ◁ X ◁ (α_ Y Z T).hom)).mp
  simp only [Preadditive.add_comp,exposed]
  refine Eq.trans ?_ ((h W X Y Z T).trans ?_)
  all_goals refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals monoidal

end CatLib.DavydovYetter.PentagonFamily
