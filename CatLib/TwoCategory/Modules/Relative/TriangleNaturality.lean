/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:07:58 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedTriangleNaturality
public import CatLib.TwoCategory.Modules.Relative.PentagonNaturality
public import CatLib.TwoCategory.Modules.Relative.UnitDensity

/-! # Naturality of the three triangle comparisons

Mark pure pairs and the tensor unit of the regular factor. The
modification equations commute at those objects by compatibility with
the point comparisons and extend to all triples by balancing and density.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option quotPrecheck false
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A B C : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    {M M' : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B}
    {N N' : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C}
    (F : M ⟶ M') (G : N ⟶ N')

local infixl:85 " ⊡ " => relativeTensorMap
local notation "I" => M.carrier × N.carrier
local notation "f" => markImages F (fun i : I => i.1)
local notation "g" => markImages G (fun i : I => i.2)

open MarkedFamily in
/-- Naturality along the short side of the middle triangle. -/
def triangleShortNaturality :
    F ⊡ 𝟙 (regular k B) ⊡ G ≫ M'.triangleShort N' ≅ M.triangleShort N ≫ F ⊡ G :=
  (Cell.triangleShortNatural (f) (g)).iso

open MarkedFamily in
/-- Naturality along the long side of the middle triangle. -/
def triangleLongNaturality :
    F ⊡ 𝟙 (regular k B) ⊡ G ≫ M'.triangleLong N' ≅ M.triangleLong N ≫ F ⊡ G :=
  (Cell.triangleLongNatural (f) (g)).iso

/-- Paste the middle triangle at the source after short-path naturality. -/
def triangleAtSource :
    F ⊡ 𝟙 (regular k B) ⊡ G ≫ M'.triangleShort N' ≅ M.triangleLong N ≫ F ⊡ G :=
  triangleShortNaturality F G ≪≫ whiskerRightIso (M.relativeTriangle N) (F ⊡ G)

/-- Paste the middle triangle at the target before long-path naturality. -/
def triangleAtTarget :
    F ⊡ 𝟙 (regular k B) ⊡ G ≫ M'.triangleShort N' ≅ M.triangleLong N ≫ F ⊡ G :=
  whiskerLeftIso (F ⊡ 𝟙 (regular k B) ⊡ G) (M'.relativeTriangle N') ≪≫ triangleLongNaturality F G

open MarkedFamily in
/-- The modification equation for the middle triangle in both variables. -/
theorem relativeTriangle_naturality :
    triangleAtSource F G = triangleAtTarget F G := by
  apply Iso.ext
  apply M.tripleUnitSecond_ext N
  intro m n
  exact Cell.app_eq (Cell.triangleAtSource (f) (g)) (Cell.triangleAtTarget (f) (g)) (m,n)

open MarkedFamily in
/-- Naturality along the long side of the left triangle. -/
def leftTriangleLongNaturality :
    𝟙 (regular k A) ⊡ F ⊡ G ≫ M'.leftTriangleLong N' ≅ M.leftTriangleLong N ≫ F ⊡ G :=
  (Cell.leftTriangleLongNatural (f) (g)).iso

open MarkedFamily in
/-- Naturality along the short side of the left triangle. -/
def leftTriangleShortNaturality :
    𝟙 (regular k A) ⊡ F ⊡ G ≫ M'.leftTriangleShort N' ≅ M.leftTriangleShort N ≫ F ⊡ G :=
  (Cell.leftTriangleShortNatural (f) (g)).iso

/-- Paste the left triangle at the source after long-path naturality. -/
def leftTriangleAtSource :
    𝟙 (regular k A) ⊡ F ⊡ G ≫ M'.leftTriangleLong N' ≅ M.leftTriangleShort N ≫ F ⊡ G :=
  leftTriangleLongNaturality F G ≪≫ whiskerRightIso (M.relativeLeftTriangle N) (F ⊡ G)

/-- Paste the left triangle at the target before short-path naturality. -/
def leftTriangleAtTarget :
    𝟙 (regular k A) ⊡ F ⊡ G ≫ M'.leftTriangleLong N' ≅ M.leftTriangleShort N ≫ F ⊡ G :=
  whiskerLeftIso (𝟙 (regular k A) ⊡ F ⊡ G) (M'.relativeLeftTriangle N') ≪≫ leftTriangleShortNaturality F G

open MarkedFamily in
/-- The modification equation for the left triangle in both variables. -/
theorem relativeLeftTriangle_naturality :
    leftTriangleAtSource F G = leftTriangleAtTarget F G := by
  apply Iso.ext
  apply M.tripleUnitFirst_ext N
  intro m n
  exact Cell.app_eq (Cell.leftTriangleAtSource (f) (g)) (Cell.leftTriangleAtTarget (f) (g)) (m,n)

open MarkedFamily in
/-- Naturality along the short side of the right triangle. -/
def rightTriangleShortNaturality :
    F ⊡ G ⊡ 𝟙 (regular k C) ≫ M'.rightTriangleShort N' ≅ M.rightTriangleShort N ≫ F ⊡ G :=
  (Cell.rightTriangleShortNatural (f) (g)).iso

open MarkedFamily in
/-- Naturality along the long side of the right triangle. -/
def rightTriangleLongNaturality :
    F ⊡ G ⊡ 𝟙 (regular k C) ≫ M'.rightTriangleLong N' ≅ M.rightTriangleLong N ≫ F ⊡ G :=
  (Cell.rightTriangleLongNatural (f) (g)).iso

/-- Paste the right triangle at the source after short-path naturality. -/
def rightTriangleAtSource :
    F ⊡ G ⊡ 𝟙 (regular k C) ≫ M'.rightTriangleShort N' ≅ M.rightTriangleLong N ≫ F ⊡ G :=
  rightTriangleShortNaturality F G ≪≫ whiskerRightIso (M.relativeRightTriangle N) (F ⊡ G)

/-- Paste the right triangle at the target before long-path naturality. -/
def rightTriangleAtTarget :
    F ⊡ G ⊡ 𝟙 (regular k C) ≫ M'.rightTriangleShort N' ≅ M.rightTriangleLong N ≫ F ⊡ G :=
  whiskerLeftIso (F ⊡ G ⊡ 𝟙 (regular k C)) (M'.relativeRightTriangle N') ≪≫ rightTriangleLongNaturality F G

open MarkedFamily in
/-- The modification equation for the right triangle in both variables. -/
theorem relativeRightTriangle_naturality :
    rightTriangleAtSource F G = rightTriangleAtTarget F G := by
  apply Iso.ext
  apply M.tripleUnitThird_ext N
  intro m n
  exact Cell.app_eq (Cell.rightTriangleAtSource (f) (g)) (Cell.rightTriangleAtTarget (f) (g)) (m,n)

end CatLib.FiniteSemisimpleBimoduleCategory
