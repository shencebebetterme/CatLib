/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:49:15 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Convolution
public import CatLib.TwoCategory.Pointed.Graded.Tensor

/-! # Graded convolution on functors and natural transformations

The action on each pair of source hom categories is a functor. Its
projection to a single ordered factorization of a degree is computed
by the Deligne product functor, both on functors and on transformations.
The identity and composition comparisons are assembled by the product
universal property.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u w
variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Form the tuple of a family of linear functors and transformations. -/
def TwoVect.tupleFunctor {I : Type} [Finite I] (D : I → TwoVect.{u,u+1} k)
    (Z : TwoVect.{u,u+1} k) :
    (∀ i, Z ⟶ D i) ⥤ (Z ⟶ TwoVect.sum D) where
  obj F := TwoVect.tupleHom D F
  map a := TwoVect.cell <| NatTrans.pi' (C := fun i => (D i).carrier) fun i => (a i).hom
  map_id _ := rfl
  map_comp _ _ := rfl

namespace GradedTwoVect
variable {G : Type w} [Group G] [Finite G] (X Y A B : GradedTwoVect k G)

/-- Act on one pair of homogeneous pieces, projecting the source tuple first. -/
def pieceFunctor (h : G) (i : Fin (Nat.card G)) :
    (X ⟶ A) × (Y ⟶ B) ⥤ ((convolution X Y).obj h ⟶ piece A B h i) :=
  ((eval k (order G i)).mapFunctor X A).prod
      ((eval k ((order G i)⁻¹ * h)).mapFunctor Y B) ⋙
    TwoVect.tensorFunctor _ _ _ _ ⋙
    precomp (piece A B h i) (TwoVect.projection (piece X Y h) i)

/-- A pair of graded functors induces a graded functor between their
convolutions, functorially on the 2-cells. -/
def convolutionFunctor :
    (X ⟶ A) × (Y ⟶ B) ⥤ (convolution X Y ⟶ convolution A B) :=
  Functor.pi' (C := fun h => (convolution X Y).obj h ⟶ (convolution A B).obj h) fun h =>
    Functor.pi' (C := fun i => (convolution X Y).obj h ⟶ piece A B h i)
      (pieceFunctor X Y A B h) ⋙ TwoVect.tupleFunctor (piece A B h) ((convolution X Y).obj h)

variable {X Y A B} {P Q : GradedTwoVect k G}

/-- Convolution of graded linear functors. -/
def convolutionHom (F : X ⟶ A) (H : Y ⟶ B) : convolution X Y ⟶ convolution A B :=
  (convolutionFunctor X Y A B).obj (F, H)

theorem convolutionHom_projection (F : X ⟶ A) (H : Y ⟶ B) (h : G) (i : Fin (Nat.card G)) :
    convolutionHom F H h ≫ (fibreDirectSum A B h).π i =
      (fibreDirectSum X Y h).π i ≫ TwoVect.tensorHom (F (order G i)) (H ((order G i)⁻¹ * h)) :=
  rfl

theorem convolutionMap_projection {F F' : X ⟶ A} {H H' : Y ⟶ B}
    (a : F ⟶ F') (b : H ⟶ H') (h : G) (i : Fin (Nat.card G)) :
    ((convolutionFunctor X Y A B).map (a ×ₘ b)) h ▷ (fibreDirectSum A B h).π i =
      (fibreDirectSum X Y h).π i ◁
        (TwoVect.tensorFunctor _ _ _ _).map (a (order G i) ×ₘ b ((order G i)⁻¹ * h)) := rfl

/-- Comparison on identities, assembled by the universal property of each fibre. -/
def convolutionIdentity (X Y : GradedTwoVect k G) :
    convolutionHom (𝟙 X) (𝟙 Y) ≅ 𝟙 (convolution X Y) :=
  Pi.isoMk fun h => (fibreDirectSum X Y h).toProductCone.isoMk fun i =>
    (fibreDirectSum X Y h).π i ◁ᵢ
      TwoVect.tensorIdentity (X.obj (order G i)) (Y.obj ((order G i)⁻¹ * h))

/-- Comparison on composites, assembled from the Deligne comparisons. -/
def convolutionComposite (F : X ⟶ A) (H : Y ⟶ B) (F' : A ⟶ P) (H' : B ⟶ Q) :
    convolutionHom F H ≫ convolutionHom F' H' ≅ convolutionHom (F ≫ F') (H ≫ H') :=
  Pi.isoMk fun h => (fibreDirectSum P Q h).toProductCone.isoMk fun i => by
    change (convolutionHom F H h ≫ convolutionHom F' H' h) ≫ (fibreDirectSum P Q h).π i ≅
      convolutionHom (F ≫ F') (H ≫ H') h ≫ (fibreDirectSum P Q h).π i
    rw [Bicategory.Strict.assoc, convolutionHom_projection, ← Bicategory.Strict.assoc,
      convolutionHom_projection, Bicategory.Strict.assoc, convolutionHom_projection]
    exact (fibreDirectSum X Y h).π i ◁ᵢ
      TwoVect.tensorComposite (F (order G i)) (H ((order G i)⁻¹ * h))
        (F' (order G i)) (H' ((order G i)⁻¹ * h))

end GradedTwoVect
end CatLib.TwoCategory
