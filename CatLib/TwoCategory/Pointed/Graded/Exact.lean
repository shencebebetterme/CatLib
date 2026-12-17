/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:51:51 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Functor

/-! # Separate linearity and exactness of graded convolution

The Deligne hom equivalence transfers separate linearity of exterior
products to the induced functors. Checking each projection gives
linearity on graded functors. Every exact sequence in either hom
category splits, so additive functors out of it are exact.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Limits Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u w
variable {k : Type u} [Field k] [IsAlgClosed k]

namespace TwoVect
variable (X Y A B : TwoVect.{u,u+1} k)

instance tensorHomEquivalenceAdditive :
    (tensorHomEquivalence X Y A).functor.Additive := ⟨rfl⟩

instance tensorHomEquivalenceLinear :
    (tensorHomEquivalence X Y A).functor.Linear k := ⟨fun _ _ => rfl⟩

variable {X Y A B}

instance exteriorLeftAdditive (H : Y ⟶ B) :
    (Prod.sectL (X ⟶ A) H ⋙ exteriorHomFunctor X Y A B).Additive where
  map_add {F F' a b} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    let T := (deligne A B).tensor
    let T' := Prod.sectL A (H.obj.obj p.2) ⋙ T.obj
    let : T'.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.property.1 _).1
    exact T'.map_add (f := a.hom.app p.1) (g := b.hom.app p.1)

instance exteriorLeftLinear (H : Y ⟶ B) :
    (Prod.sectL (X ⟶ A) H ⋙ exteriorHomFunctor X Y A B).Linear k where
  map_smul a r := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    let T := (deligne A B).tensor
    let T' := Prod.sectL A (H.obj.obj p.2) ⋙ T.obj
    let : T'.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.property.1 _).1
    let : T'.Linear k := (T.property.1 _).2
    exact T'.map_smul r (a.hom.app p.1)

instance exteriorRightAdditive (F : X ⟶ A) :
    (Prod.sectR F (Y ⟶ B) ⋙ exteriorHomFunctor X Y A B).Additive where
  map_add {H H' a b} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    let T := (deligne A B).tensor
    let T' := Prod.sectR (F.obj.obj p.1) B ⋙ T.obj
    let : T'.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.property.2 _).1
    exact T'.map_add (f := a.hom.app p.2) (g := b.hom.app p.2)

instance exteriorRightLinear (F : X ⟶ A) :
    (Prod.sectR F (Y ⟶ B) ⋙ exteriorHomFunctor X Y A B).Linear k where
  map_smul a r := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext p
    let T := (deligne A B).tensor
    let T' := Prod.sectR (F.obj.obj p.1) B ⋙ T.obj
    let : T'.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.property.2 _).1
    let : T'.Linear k := (T.property.2 _).2
    exact T'.map_smul r (a.hom.app p.2)

instance tensorLeftAdditive (H : Y ⟶ B) :
    (Prod.sectL (X ⟶ A) H ⋙ tensorFunctor X Y A B).Additive :=
  inferInstanceAs ((Prod.sectL (X ⟶ A) H ⋙ exteriorHomFunctor X Y A B) ⋙
    (tensorHomEquivalence X Y (tensor A B)).inverse).Additive

instance tensorLeftLinear (H : Y ⟶ B) :
    (Prod.sectL (X ⟶ A) H ⋙ tensorFunctor X Y A B).Linear k :=
  inferInstanceAs (((Prod.sectL (X ⟶ A) H ⋙ exteriorHomFunctor X Y A B) ⋙
    (tensorHomEquivalence X Y (tensor A B)).inverse).Linear k)

instance tensorRightAdditive (F : X ⟶ A) :
    (Prod.sectR F (Y ⟶ B) ⋙ tensorFunctor X Y A B).Additive :=
  inferInstanceAs ((Prod.sectR F (Y ⟶ B) ⋙ exteriorHomFunctor X Y A B) ⋙
    (tensorHomEquivalence X Y (tensor A B)).inverse).Additive

instance tensorRightLinear (F : X ⟶ A) :
    (Prod.sectR F (Y ⟶ B) ⋙ tensorFunctor X Y A B).Linear k :=
  inferInstanceAs (((Prod.sectR F (Y ⟶ B) ⋙ exteriorHomFunctor X Y A B) ⋙
    (tensorHomEquivalence X Y (tensor A B)).inverse).Linear k)

end TwoVect

namespace GradedTwoVect
variable {G : Type w} [Group G] [Finite G] {X Y A B : GradedTwoVect k G}

/-- Fixing the right input gives the ordinary additive functor on each piece. -/
def leftPiece (X A : GradedTwoVect k G) (H : Y ⟶ B) (h : G) (i : Fin (Nat.card G)) :
    (X.obj (order G i) ⟶ A.obj (order G i)) ⥤ ((convolution X Y).obj h ⟶ piece A B h i) :=
  (Prod.sectL _ (H ((order G i)⁻¹ * h)) ⋙ TwoVect.tensorFunctor _ _ _ _) ⋙
    precomp (piece A B h i) (TwoVect.projection (piece X Y h) i)

instance leftPieceAdditive (H : Y ⟶ B) (h : G) (i : Fin (Nat.card G)) :
    (leftPiece X A H h i).Additive := by unfold leftPiece; infer_instance

instance leftPieceLinear (H : Y ⟶ B) (h : G) (i : Fin (Nat.card G)) :
    (leftPiece X A H h i).Linear k := by unfold leftPiece; infer_instance

/-- Fixing the left input gives the ordinary additive functor on each piece. -/
def rightPiece (Y B : GradedTwoVect k G) (F : X ⟶ A) (h : G) (i : Fin (Nat.card G)) :
    (Y.obj ((order G i)⁻¹ * h) ⟶ B.obj ((order G i)⁻¹ * h)) ⥤
      ((convolution X Y).obj h ⟶ piece A B h i) :=
  (Prod.sectR (F (order G i)) _ ⋙ TwoVect.tensorFunctor _ _ _ _) ⋙
    precomp (piece A B h i) (TwoVect.projection (piece X Y h) i)

instance rightPieceAdditive (F : X ⟶ A) (h : G) (i : Fin (Nat.card G)) :
    (rightPiece Y B F h i).Additive := by unfold rightPiece; infer_instance

instance rightPieceLinear (F : X ⟶ A) (h : G) (i : Fin (Nat.card G)) :
    (rightPiece Y B F h i).Linear k := by unfold rightPiece; infer_instance

instance convolutionLeftAdditive (H : Y ⟶ B) :
    (Prod.sectL (X ⟶ A) H ⋙ convolutionFunctor X Y A B).Additive where
  map_add {F F' a b} := by
    funext h
    apply (fibreDirectSum A B h).toProductCone.hom_ext
    intro i
    exact (leftPiece X A H h i).map_add (f := a (order G i)) (g := b (order G i))

instance convolutionLeftLinear (H : Y ⟶ B) :
    (Prod.sectL (X ⟶ A) H ⋙ convolutionFunctor X Y A B).Linear k where
  map_smul a r := by
    funext h
    apply (fibreDirectSum A B h).toProductCone.hom_ext
    intro i
    exact (leftPiece X A H h i).map_smul r (a (order G i))

instance convolutionRightAdditive (F : X ⟶ A) :
    (Prod.sectR F (Y ⟶ B) ⋙ convolutionFunctor X Y A B).Additive where
  map_add {H H' a b} := by
    funext h
    apply (fibreDirectSum A B h).toProductCone.hom_ext
    intro i
    exact (rightPiece Y B F h i).map_add
      (f := a ((order G i)⁻¹ * h)) (g := b ((order G i)⁻¹ * h))

instance convolutionRightLinear (F : X ⟶ A) :
    (Prod.sectR F (Y ⟶ B) ⋙ convolutionFunctor X Y A B).Linear k where
  map_smul a r := by
    funext h
    apply (fibreDirectSum A B h).toProductCone.hom_ext
    intro i
    exact (rightPiece Y B F h i).map_smul r (a ((order G i)⁻¹ * h))

theorem exactLeft (X A : GradedTwoVect k G) (H : Y ⟶ B) :
    PreservesFiniteLimits (Prod.sectL (X ⟶ A) H ⋙ convolutionFunctor X Y A B) ∧
    PreservesFiniteColimits (Prod.sectL (X ⟶ A) H ⋙ convolutionFunctor X Y A B) := by
  let (f : X ⟶ A) := projective_of_semisimple (LocallyFiniteSemisimple.semisimple (k := k)) f
  exact exact_of_all_projective _

theorem exactRight (Y B : GradedTwoVect k G) (F : X ⟶ A) :
    PreservesFiniteLimits (Prod.sectR F (Y ⟶ B) ⋙ convolutionFunctor X Y A B) ∧
    PreservesFiniteColimits (Prod.sectR F (Y ⟶ B) ⋙ convolutionFunctor X Y A B) := by
  let (f : Y ⟶ B) := projective_of_semisimple (LocallyFiniteSemisimple.semisimple (k := k)) f
  exact exact_of_all_projective _

/-- The graded tensor product, bundled as a bilinear functor exact in each variable. -/
def convolutionBilinear (X Y A B : GradedTwoVect k G) :
    RightExactBilinearFunctor k (X ⟶ A) (Y ⟶ B) (convolution X Y ⟶ convolution A B) :=
  ⟨convolutionFunctor X Y A B, fun H => ⟨(exactLeft X A H).2, inferInstance⟩,
    fun F => ⟨(exactRight Y B F).2, inferInstance⟩⟩

end GradedTwoVect
end CatLib.TwoCategory
