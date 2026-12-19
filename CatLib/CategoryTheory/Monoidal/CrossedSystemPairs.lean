/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:14:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemPentagon
public import CatLib.CategoryTheory.Monoidal.FactorSplitting

/-! # The crossed product on homogeneous pairs -/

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

/-- Product of pairs, with the fixed right-associated convention. -/
abbrev mul (g h : G) (X Y : D) := X ⊗ (P.R g h).obj Y

/-- Reassociation beginning with a line. -/
def move (l : G) (p : g*h = m) (q : h*l = n) (Y Z : D) :
    (P.R g n).obj (P.mul h l Y Z) ≅ (P.R g h).obj Y ⊗ (P.R m l).obj Z :=
  split ((P.translation g n).δ Y ((P.R h l).obj Z)) (P.compose l p q Z)

/-- Inverse associator of three pairs, as in Galindo §3.3. -/
def reassociate (l : G) (p : g*h = m) (q : h*l = n) (X Y Z : D) :
    P.mul g n X (P.mul h l Y Z) ≅ P.mul m l (P.mul g h X Y) Z :=
  whiskerLeftIso X (P.move l p q Y Z) ≪≫ (α_ _ _ _).symm

theorem map_split (g h : G) {A X Y Z B : D} (f : X ≅ Y ⊗ Z)
    (b : (P.R g h).obj Z ≅ A ⊗ B) :
    (P.R g h).map f.hom ≫ (split ((P.translation g h).δ Y Z) b).hom =
      (split ((P.translation g h).lift f) b).hom := by
  simp only [split,lift,Iso.trans_hom,Functor.mapIso_hom,assoc]

variable {P} (H : P.Coherent)
include H

theorem Coherent.compose_pentagon (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) (V : D) :
    (split ((P.translation g i).lift (P.compose b q u V)) (P.compose b e v V)).hom ≫
        (P.omegaAt l p q).hom ▷ (P.R j b).obj V =
      (split (P.compose o p w ((P.R l b).obj V)) (P.compose b d u V)).hom := by
  simpa only [split,lift,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    Functor.mapIso_hom,assoc] using! H.translation_pentagon b p q u d e v w V

theorem Coherent.move_pentagon (b : G) (p : g*h = m) (q : h*l = n) (u : l*b = o)
    (d : m*l = j) (e : g*n = j) (v : n*b = i) (w : h*o = i) (Z V : D) :
    (P.R g i).map (P.move b q u Z V).hom ≫
        (P.move b e v ((P.R h l).obj Z) V).hom ≫ (P.compose l p q Z).hom ▷ (P.R j b).obj V =
      (split (P.compose o p w (P.mul l b Z V)) (P.move b d u Z V)).hom := by
  rw [← assoc]
  erw [P.map_split g i (P.move b q u Z V) (P.compose b e v V)]
  have r := (P.translation g i).lift_split
    ((P.translation h o).δ Z ((P.R l b).obj V)) (P.compose b q u V)
  have a := split_left (P.compose b e v V) _ r
  have z := split_extend (H.compose_linear o p w Z ((P.R l b).obj V))
    _ _ _ _ (H.compose_pentagon b p q u d e v w V)
  refine Eq.trans ?_ ((congrArg (· ≫ _) a).trans z)
  simp only [compose,pass,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,comp_whiskerRight,assoc,
    FactorTranslation.right]
  rfl

end CatLib.CrossedSystem
