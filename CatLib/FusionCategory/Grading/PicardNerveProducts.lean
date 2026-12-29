/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:59:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardSectorAssociativity
public import CatLib.FusionCategory.Grading.PicardNerveFrame

/-! # Normalized sectors on the two-skeleton of the Picard nerve

A single representative is chosen at every vertex of the Picard
groupoid. In particular every representative in the neutral class
is replaced by the regular bimodule before any group acts.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

variable (nd : IsMugerNondegenerate C) (M N X : PicardModule k C) (v : M.product N ⟶ X)
local notation "J" => normalizedPieceEquiv

/-- The balanced product after changing the three edge representatives. -/
def normalizedTriangle :
    BimoduleTensorProduct.{u,u+1} k C C C (normalizedPiece M).carrier
      (normalizedPiece N).carrier (normalizedPiece X).carrier :=
  normalizedProduct M N X (triangleProduct.{u,u+1} nd M N X v)

theorem normalizedTriangle_map :
    (normalizedTriangle nd M N X v).IsProductMap (triangleProduct.{u,u+1} nd M N X v)
      (J M) (J N) (J X) :=
  normalizedProduct_map M N X _

/-- A balanced change of the chosen representatives, with its actual
comparison isomorphism. -/
def normalizedPairChange :
    BalancedBifunctor.PairChange (normalizedTriangle nd M N X v).outer
      (triangleProduct.{u,u+1} nd M N X v).outer (J M).functor (J N).functor (J X).functor :=
  ⟨(normalizedTriangle_map nd M N X v).choose,(normalizedTriangle_map nd M N X v).choose_spec⟩

variable {B : Type*} [Category* B] [MonoidalCategory B]
    (F : B ⥤ PicardModule k C) [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]

/-- A strong monoidal functor to the Picard groupoid presents every
two-simplex of its source by a normalized sector product. -/
def nerveProducts : BrauerPicardFrame k C B :=
  letI := monoidal k C nd
  { obj := fun x => ⟨normalizedPiece (F.obj x),normalizedPiece_invertible (F.obj x)⟩
    product := fun {x y z} a =>
      normalizedTriangle nd (F.obj x) (F.obj y) (F.obj z) (μ F x y ≫ F.map a) }

end CatLib.PicardModule
