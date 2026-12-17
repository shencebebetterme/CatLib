/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:06:09 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedUnits
public import CatLib.TwoCategory.Modules.Relative.MarkedPentagonNaturality

/-! # The naturality squares for the three triangles

The short and long routes have naturality squares obtained by tensoring
the unit squares and pasting with the associator square. Both sides of
each modification equation are compatible with the marked points.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily.Cell
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    {M M' : MarkedFamily k I A B} {N N' : MarkedFamily k I B C}
    (F : Arrow M M') (G : Arrow N N')

local infixl:71 " ⊠ " => MarkedFamily.tensor
local infixr:65 " ⋆ " => Arrow.comp
local infixl:71 " ⊡ " => Arrow.tensor
local notation "ι" => Arrow.id
local notation "α" => Arrow.assoc
local notation "U" => MarkedFamily.unit k I
local notation "ℓ" => Arrow.leftUnit
local notation "r" => Arrow.rightUnit

def triangleShortNatural :
    Cell (F ⊡ ι ((U) B) ⊡ G ⋆ r M' ⊡ ι N') (r M ⊡ ι N ⋆ F ⊡ G) :=
  (rightUnitNatural F).naturalOnRight G

def triangleLongNatural :
    Cell (F ⊡ ι ((U) B) ⊡ G ⋆ (α M' ((U) B) N' ⋆ ι M' ⊡ ℓ N')) ((α M ((U) B) N ⋆ ι M ⊡ ℓ N) ⋆ F ⊡ G) :=
  (assocNatural F (ι ((U) B)) G).pasteNatural ((leftUnitNatural G).naturalOnLeft F)

def triangleAtSource :
    Cell (F ⊡ ι ((U) B) ⊡ G ⋆ r M' ⊡ ι N') ((α M ((U) B) N ⋆ ι M ⊡ ℓ N) ⋆ F ⊡ G) :=
  (triangleShortNatural F G).trans ((triangle M N).post (F ⊡ G))

def triangleAtTarget :
    Cell (F ⊡ ι ((U) B) ⊡ G ⋆ r M' ⊡ ι N') ((α M ((U) B) N ⋆ ι M ⊡ ℓ N) ⋆ F ⊡ G) :=
  ((triangle M' N').pre (F ⊡ ι ((U) B) ⊡ G)).trans (triangleLongNatural F G)

def leftTriangleLongNatural :
    Cell (ι ((U) A) ⊡ F ⊡ G ⋆ (α ((U) A) M' N' ⋆ ℓ (M' ⊠ N'))) ((α ((U) A) M N ⋆ ℓ (M ⊠ N)) ⋆ F ⊡ G) :=
  (assocNatural (ι ((U) A)) F G).pasteNatural (leftUnitNatural (F ⊡ G))

def leftTriangleShortNatural :
    Cell (ι ((U) A) ⊡ F ⊡ G ⋆ ℓ M' ⊡ ι N') (ℓ M ⊡ ι N ⋆ F ⊡ G) :=
  (leftUnitNatural F).naturalOnRight G

def leftTriangleAtSource :
    Cell (ι ((U) A) ⊡ F ⊡ G ⋆ (α ((U) A) M' N' ⋆ ℓ (M' ⊠ N'))) (ℓ M ⊡ ι N ⋆ F ⊡ G) :=
  (leftTriangleLongNatural F G).trans ((leftTriangle M N).post (F ⊡ G))

def leftTriangleAtTarget :
    Cell (ι ((U) A) ⊡ F ⊡ G ⋆ (α ((U) A) M' N' ⋆ ℓ (M' ⊠ N'))) (ℓ M ⊡ ι N ⋆ F ⊡ G) :=
  ((leftTriangle M' N').pre (ι ((U) A) ⊡ F ⊡ G)).trans (leftTriangleShortNatural F G)

def rightTriangleShortNatural :
    Cell (F ⊡ G ⊡ ι ((U) C) ⋆ r (M' ⊠ N')) (r (M ⊠ N) ⋆ F ⊡ G) :=
  rightUnitNatural (F ⊡ G)

def rightTriangleLongNatural :
    Cell (F ⊡ G ⊡ ι ((U) C) ⋆ (α M' N' ((U) C) ⋆ ι M' ⊡ r N')) ((α M N ((U) C) ⋆ ι M ⊡ r N) ⋆ F ⊡ G) :=
  (assocNatural F G (ι ((U) C))).pasteNatural ((rightUnitNatural G).naturalOnLeft F)

def rightTriangleAtSource :
    Cell (F ⊡ G ⊡ ι ((U) C) ⋆ r (M' ⊠ N')) ((α M N ((U) C) ⋆ ι M ⊡ r N) ⋆ F ⊡ G) :=
  (rightTriangleShortNatural F G).trans ((rightTriangle M N).post (F ⊡ G))

def rightTriangleAtTarget :
    Cell (F ⊡ G ⊡ ι ((U) C) ⋆ r (M' ⊠ N')) ((α M N ((U) C) ⋆ ι M ⊡ r N) ⋆ F ⊡ G) :=
  ((rightTriangle M' N').pre (F ⊡ G ⊡ ι ((U) C))).trans (rightTriangleLongNatural F G)

end CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily.Cell
