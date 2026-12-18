/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:07:15 +08:00
-/
module

public import CatLib.FusionCategory.Braid.FiberDimension
public import CatLib.FusionCategory.Braid.ExteriorBlocks
public import CatLib.FusionCategory.Braid.HomogeneousMove

/-! # Squaring a family of central blocks -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory DeligneTensorProduct
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

section

open FusionCenter
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses k C) (Z : Center C) (h : S.property Z.1)

/-- A central object supported on a fusion subcategory has a canonical
half-braiding with its objects. -/
def restrictObj : Center S.Category :=
  ⟨⟨Z.1,h⟩, {
    β X := S.property.isoMk (Z.2.β X.obj)
    naturality f := S.property.hom_ext (Z.2.naturality f.hom)
    monoidal X Y := S.property.hom_ext (Z.2.monoidal X.obj Y.obj) }⟩

end

namespace Blocks

open Frobenius FusionCenter
attribute [local instance] fusionProductCategory ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [Fintype (SimpleClass (FusionProduct k C C))] {γ : FusionGrading k C G}
local notation "Q" => FusionProduct k C C
local notation "S" => diagonalClasses (productGrading γ γ)
local notation "T" => ofFusion k C C
set_option quotPrecheck false
local notation "J" => (ofFusion k C C).tensor.obj

variable {A : Type u} [CommGroup A] (B : Blocks γ A)
  [Fintype (SimpleClass (fiberSquare γ))]
local notation "Z" => (ofFusion k C C).centerExterior.obj (B.Y,B.Y)

def squaredObject : Center (fiberSquare γ) :=
  restrictObj (S) (Z) (product_diagonal γ B.neutral B.neutral)

def paired (i : A × A) : B.squaredObject.1 ⟶ B.squaredObject.1 :=
  (S).property.homMk ((J).map (B.p i.1 ×ₘ B.p i.2))

theorem paired_move {g : G} {X : fiberSquare γ}
    (hx : (squareGrading γ).component k (fiberSquare γ) g X) (i : A × A) :
    B.paired i ▷ X ≫ (B.squaredObject.2.β X).hom =
      (B.squaredObject.2.β X).hom ≫ X ◁ B.paired (B.perm g i.1,B.perm g i.2) := by
  apply move_of_simples B.squaredObject _ _ hx
  intro j hj
  obtain ⟨l,m,hl,hm,⟨e⟩⟩ := square_label γ j
  apply (S).property.hom_ext
  have h := external_move (T) B.Y
    (B.move ((γ.component_simple_rep _ l).mpr (hl.trans hj)) i.1)
    (B.move ((γ.component_simple_rep _ m).mpr (hm.trans hj)) i.2)
  exact move_iso (k := k) (C := Q) (Z)
    ((J).map (B.p i.1 ×ₘ B.p i.2))
    ((J).map (B.p (B.perm g i.1) ×ₘ B.p (B.perm g i.2))) e h

/-- Restrict the exterior square to the equal-degree subcategory.
Two simultaneous crossings act on the blocks by the same permutation. -/
def square : Blocks (squareGrading γ) (A × A) where
  Y := B.squaredObject
  neutral := square_component γ B.squaredObject.1 (product_support γ B.neutral B.neutral)
  p := B.paired
  nz i h := map_nonzero (T) _ _ (B.nz i.1) (B.nz i.2) (congrArg (fun p : B.squaredObject.1 ⟶ B.squaredObject.1 => p.hom) h)
  idem i := by
    apply (S).property.hom_ext
    change (J).map (B.p i.1 ×ₘ B.p i.2) ≫ (J).map (B.p i.1 ×ₘ B.p i.2) = (J).map _
    rw [← (J).map_comp]
    exact congrArg (J).map (Prod.ext (B.idem i.1) (B.idem i.2))
  orth i j ne := by
    apply (S).property.hom_ext
    change (J).map (B.p i.1 ×ₘ B.p i.2) ≫ (J).map (B.p j.1 ×ₘ B.p j.2) = 0
    rw [← (J).map_comp]
    change (J).map ((B.p i.1 ≫ B.p j.1) ×ₘ (B.p i.2 ≫ B.p j.2)) = 0
    by_cases h : i.1 = j.1
    · rw [B.orth _ _ (show i.2 ≠ j.2 from fun e => ne (Prod.ext h e)),map_zero_right]
    · rw [B.orth _ _ h,map_zero_left]
  perm g := (B.perm g).prodCongr (B.perm g)
  one i := Prod.ext (B.one i.1) (B.one i.2)
  move hx i := B.paired_move hx i
  b := FourSquaresPairing.double B.b
  sep i j h := Prod.ext (B.sep _ _ fun l => by simpa using h (l,1))
    (B.sep _ _ fun l => by simpa using h (1,l))
  eigen i j := by
    apply (S).property.hom_ext
    exact external_eigen (T) B.Y _ _ _ _ _ _ (B.eigen i.1 j.1) (B.eigen i.2 j.2)

end Blocks

end CatLib.DiagonalBraid
