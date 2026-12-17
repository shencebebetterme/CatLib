/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:23:32 +08:00
-/
module

public import CatLib.TwoCategory.Monoidal.Cells

/-! # Modification laws for the pentagonator and the three unit comparisons

The naturality isomorphisms for paths of associators and unitors are
obtained by pasting their component squares and tensoring with identities.
For each comparison the law identifies its two pastings with these squares,
one at the source and the other at the target of the given 1-cells.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.MonoidalCells
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] (S : MonoidalCells B)

local infixl:85 " ⊠ " => S.obj
local infixl:85 " ⊡ " => S.map

section
variable {L M N L' M' N' : B} {f : L ⟶ L'} {g : M ⟶ M'} {h : N ⟶ N'}
    {a : L ⟶ M} {b : M ⟶ N} {a' : L' ⟶ M'} {b' : M' ⟶ N'}

/-- Compose two naturality squares along a shared side. -/
def pasteNatural (p : f ≫ a' ≅ a ≫ g) (q : g ≫ b' ≅ b ≫ h) :
    f ≫ (a' ≫ b') ≅ (a ≫ b) ≫ h :=
  (α_ f a' b').symm ≪≫ whiskerRightIso p b' ≪≫
    α_ a g b' ≪≫ whiskerLeftIso a q ≪≫ (α_ a b h).symm

/-- Tensor a naturality square with an identity square on its right. -/
def naturalOnRight {X Y : B} (p : f ≫ a' ≅ a ≫ g) (v : X ⟶ Y) :
    f ⊡ v ≫ a' ⊡ 𝟙 Y ≅ a ⊡ 𝟙 X ≫ g ⊡ v :=
  S.tensorComp f v a' (𝟙 Y) ≪≫ S.mapIso p ((ρ_ v) ≪≫ (λ_ v).symm) ≪≫
    (S.tensorComp a (𝟙 X) g v).symm

/-- Tensor a naturality square with an identity square on its left. -/
def naturalOnLeft {X Y : B} (p : f ≫ a' ≅ a ≫ g) (v : X ⟶ Y) :
    v ⊡ f ≫ 𝟙 Y ⊡ a' ≅ 𝟙 X ⊡ a ≫ v ⊡ g :=
  S.tensorComp v f (𝟙 Y) a' ≪≫ S.mapIso ((ρ_ v) ≪≫ (λ_ v).symm) p ≪≫
    (S.tensorComp (𝟙 X) a v g).symm

end

section
variable {M M' N N' P P' Q Q' : B}
    (F : M ⟶ M') (G : N ⟶ N') (H : P ⟶ P') (K : Q ⟶ Q')

/-- Naturality of the two-associator route. -/
def pentagonShortNaturality :
    F ⊡ G ⊡ H ⊡ K ≫ (S.assoc (M' ⊠ N') P' Q' ≫ S.assoc M' N' (P' ⊠ Q')) ≅
      (S.assoc (M ⊠ N) P Q ≫ S.assoc M N (P ⊠ Q)) ≫ F ⊡ (G ⊡ (H ⊡ K)) :=
  pasteNatural (S.assocNatural (F ⊡ G) H K) (S.assocNatural F G (H ⊡ K))

/-- Naturality of the three-associator route. -/
def pentagonLongNaturality :
    F ⊡ G ⊡ H ⊡ K ≫
      ((S.assoc M' N' P' ⊡ 𝟙 Q' ≫ S.assoc M' (N' ⊠ P') Q') ≫ 𝟙 M' ⊡ S.assoc N' P' Q') ≅
      ((S.assoc M N P ⊡ 𝟙 Q ≫ S.assoc M (N ⊠ P) Q) ≫ 𝟙 M ⊡ S.assoc N P Q) ≫
        F ⊡ (G ⊡ (H ⊡ K)) :=
  pasteNatural
    (pasteNatural (S.naturalOnRight (S.assocNatural F G H) K) (S.assocNatural F (G ⊡ H) K))
    (S.naturalOnLeft (S.assocNatural G H K) F)

def pentagonatorAtSource :=
  S.pentagonShortNaturality F G H K ≪≫
    whiskerRightIso (S.pentagon M N P Q) (F ⊡ (G ⊡ (H ⊡ K)))

def pentagonatorAtTarget :=
  whiskerLeftIso (F ⊡ G ⊡ H ⊡ K) (S.pentagon M' N' P' Q') ≪≫
    S.pentagonLongNaturality F G H K

/-- Naturality of the middle triangle along its right unitor. -/
def triangleShortNaturality :=
  S.naturalOnRight (S.rightUnitNatural F) G

/-- Naturality of the middle triangle along its associator and left unitor. -/
def triangleLongNaturality :=
  pasteNatural (S.assocNatural F (𝟙 S.unit) G) (S.naturalOnLeft (S.leftUnitNatural G) F)

def triangleAtSource :=
  S.triangleShortNaturality F G ≪≫ whiskerRightIso (S.triangle M N) (F ⊡ G)

def triangleAtTarget :=
  whiskerLeftIso (F ⊡ 𝟙 S.unit ⊡ G) (S.triangle M' N') ≪≫ S.triangleLongNaturality F G

/-- Naturality of the left triangle along its associator and left unitor. -/
def leftTriangleLongNaturality :=
  pasteNatural (S.assocNatural (𝟙 S.unit) F G) (S.leftUnitNatural (F ⊡ G))

/-- Naturality of the left triangle along its tensored left unitor. -/
def leftTriangleShortNaturality :=
  S.naturalOnRight (S.leftUnitNatural F) G

def leftTriangleAtSource :=
  S.leftTriangleLongNaturality F G ≪≫ whiskerRightIso (S.leftTriangle M N) (F ⊡ G)

def leftTriangleAtTarget :=
  whiskerLeftIso (𝟙 S.unit ⊡ F ⊡ G) (S.leftTriangle M' N') ≪≫ S.leftTriangleShortNaturality F G

/-- Naturality of the right triangle along its right unitor. -/
def rightTriangleShortNaturality :=
  S.rightUnitNatural (F ⊡ G)

/-- Naturality of the right triangle along its associator and tensored right unitor. -/
def rightTriangleLongNaturality :=
  pasteNatural (S.assocNatural F G (𝟙 S.unit)) (S.naturalOnLeft (S.rightUnitNatural G) F)

def rightTriangleAtSource :=
  S.rightTriangleShortNaturality F G ≪≫ whiskerRightIso (S.rightTriangle M N) (F ⊡ G)

def rightTriangleAtTarget :=
  whiskerLeftIso (F ⊡ G ⊡ 𝟙 S.unit) (S.rightTriangle M' N') ≪≫ S.rightTriangleLongNaturality F G

end

/-- The pentagonator and all three unit comparisons are modifications. -/
structure Naturality : Prop where
  pentagon {M M' N N' P P' Q Q' : B}
      (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') (l : Q ⟶ Q') :
    S.pentagonatorAtSource f g h l = S.pentagonatorAtTarget f g h l
  triangle {M M' N N' : B} (f : M ⟶ M') (g : N ⟶ N') :
    S.triangleAtSource f g = S.triangleAtTarget f g
  leftTriangle {M M' N N' : B} (f : M ⟶ M') (g : N ⟶ N') :
    S.leftTriangleAtSource f g = S.leftTriangleAtTarget f g
  rightTriangle {M M' N N' : B} (f : M ⟶ M') (g : N ⟶ N') :
    S.rightTriangleAtSource f g = S.rightTriangleAtTarget f g

end CatLib.TwoCategory.MonoidalCells
