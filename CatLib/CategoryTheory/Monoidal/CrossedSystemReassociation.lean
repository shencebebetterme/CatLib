/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:16:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemPairs
public import CatLib.CategoryTheory.Monoidal.FactorPrefix

/-! # The full pentagon of a crossed product from the reduced equations -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem
open CategoryTheory MonoidalCategory Category FactorTrees FactorTransport
open FactorSquare FactorTranslation
set_option maxHeartbeats 900000
set_option backward.defeqAttrib.useBackward true
variable {G D : Type*} [Group G] [Category* D] [MonoidalCategory D] (P : CrossedSystem G D)
    {g h l m n o i j : G}
set_option backward.isDefEq.respectTransparency false

variable {P} (H : P.Coherent)
include H

theorem Coherent.pair_pentagon (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) (Y Z V : D) :
    (P.R g i).map (P.reassociate b q u Y Z V).hom ≫
        (P.move b e v (P.mul h l Y Z) V).hom ≫ (P.move l p q Y Z).hom ▷ (P.R j b).obj V =
      (split (P.move o p w Y (P.mul l b Z V)) (P.move b d u Z V)).hom := by
  have a := inner_prefix (P.translation g i) Y (P.move b q u Z V) (P.compose b e v V)
    (P.compose o p w (P.mul l b Z V)) (P.move b d u Z V) (P.compose l p q Z).hom
    (H.move_pentagon b p q u d e v w Z V)
  simpa only [reassociate,move,split,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,
    whiskerLeftIso_hom,FactorTranslation.right,assoc] using! a

/-- Galindo §3.3, with all four neutral inputs arbitrary. No ambient extension is assumed. -/
theorem Coherent.pentagon_pairs (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) (X Y Z V : D) :
    X ◁ (P.R g i).map (P.reassociate b q u Y Z V).hom ≫
        (P.reassociate b e v X (P.mul h l Y Z) V).hom ≫
        (P.reassociate l p q X Y Z).hom ▷ (P.R j b).obj V =
      (P.reassociate o p w X Y (P.mul l b Z V)).hom ≫
        (P.reassociate b d u (P.mul g h X Y) Z V).hom :=
  outer_prefix X _ (P.move b e v (P.mul h l Y Z) V)
    (P.move o p w Y (P.mul l b Z V)) (P.move b d u Z V) _ (H.pair_pentagon b p q u d e v w Y Z V)

end CatLib.CrossedSystem
