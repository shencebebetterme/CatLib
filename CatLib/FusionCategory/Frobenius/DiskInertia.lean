/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:25:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndTwist
public import CatLib.FusionCategory.Frobenius.IntervalFaces

/-! # Pair twists on four representable points of an ind-object -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory MonObj Limits
open scoped IndTensor Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)
local notation "P" => IndTensor.pair


variable {A B D E : C} {X Y Z : Ind C}

@[reassoc] theorem left_map (x : (Ind.yoneda (C := C)).obj A ⟶ X) (y : (Ind.yoneda (C := C)).obj B ⟶ Y) (f : Y ⟶ Z) :
    P x y ≫ X ◁ f = P x (y ≫ f) := by
  change P x y ≫ IndTensor.push (𝟙 X) f = _
  rw [IndTensor.pair_push,Category.comp_id]

@[reassoc] theorem right_map (x : (Ind.yoneda (C := C)).obj A ⟶ X) (y : (Ind.yoneda (C := C)).obj B ⟶ Y) (f : X ⟶ Z) :
    P x y ≫ f ▷ Y = P (x ≫ f) y := by
  change P x y ≫ IndTensor.push f (𝟙 Y) = _
  rw [IndTensor.pair_push,Category.comp_id]

@[reassoc] theorem associate (x : (Ind.yoneda (C := C)).obj A ⟶ X) (y : (Ind.yoneda (C := C)).obj B ⟶ Y) (z : (Ind.yoneda (C := C)).obj D ⟶ Z) :
    P (P x y) z ≫ (α_ X Y Z).hom = (J).map (α_ A B D).hom ≫ P x (P y z) :=
  IndTensor.pair_assoc x y z

@[reassoc] theorem unassociate (x : (Ind.yoneda (C := C)).obj A ⟶ X) (y : (Ind.yoneda (C := C)).obj B ⟶ Y) (z : (Ind.yoneda (C := C)).obj D ⟶ Z) :
    P x (P y z) ≫ (α_ X Y Z).inv = (J).map (α_ A B D).inv ≫ P (P x y) z :=
  IndTensor.pair_assocInv x y z

variable (t : BraidingTwist C)
local notation "θ" => t.θ.hom.app

/-- Middle pair of the four slots in chain order. -/
def middle (A B D E : C) : ((A ⊗ B) ⊗ D) ⊗ E ⟶ ((A ⊗ B) ⊗ D) ⊗ E :=
  ((α_ A B D).hom ≫ A ◁ θ (B ⊗ D) ≫ (α_ A B D).inv) ▷ E

/-- First pair of the four slots in chain order. -/
def first (A B D E : C) : ((A ⊗ B) ⊗ D) ⊗ E ⟶ ((A ⊗ B) ⊗ D) ⊗ E :=
  (α_ (A ⊗ B) D E).hom ≫ θ (A ⊗ B) ▷ (D ⊗ E) ≫ (α_ (A ⊗ B) D E).inv

variable (a : (Ind.yoneda (C := C)).obj A ⟶ X) (b : (Ind.yoneda (C := C)).obj B ⟶ X)
    (d : (Ind.yoneda (C := C)).obj D ⟶ X) (e : (Ind.yoneda (C := C)).obj E ⟶ X)

@[reassoc] theorem twist_middle :
    P (P (P a b) d) e ≫ Hochschild.twistZero X (indTwist t (X ⊗ X)) =
    (J).map (middle t A B D E) ≫ P (P (P a b) d) e := by
  rw [Hochschild.twistZero,right_map,associate_assoc,left_map_assoc,indTwist_point (X := X ⊗ X) t (P b d),
    ← IndTensor.pair_pre_right (t.θ.hom.app (B ⊗ D)) a (P b d),Category.assoc,unassociate,middle,IndTensor.pair_pre_left,
    Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc]

@[reassoc] theorem twist_first :
    P (P (P a b) d) e ≫ Hochschild.twistOne X (indTwist t (X ⊗ X)) =
    (J).map (first t A B D E) ≫ P (P (P a b) d) e := by
  erw [Hochschild.twistOne,associate_assoc (P a b) d e,right_map_assoc (P a b) (P d e),indTwist_point t (P a b),
    ← IndTensor.pair_pre_left,Category.assoc,unassociate (P a b) d e,first,
    Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc]

end CatLib.Frobenius.Disk
