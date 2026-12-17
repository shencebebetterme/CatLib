/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:00:33 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Basic
public import CatLib.CategoryTheory.Semisimple.Deligne
public import CatLib.CategoryTheory.Abelian.DeligneFunctor

/-! # Deligne products of split 2-vector spaces

A model graded by pairs of simple labels gives the product, its universal
property on the actual hom categories of 2Vect and the induced tensor of
1-cells. Over an algebraically closed field the splitting is automatic.
This file does not construct a monoidal bicategory coherence package.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory
open DeligneTensorProduct
universe u v w

/-- The number of isomorphism classes of simple objects. -/
def rank {k : Type w} [Field k] (X : TwoVect.{v,u} k) : ℕ := Nat.card (SimpleClass X)

/-- Finite-dimensional vector spaces graded by a finite set of labels. -/
def graded (k : Type u) [Field k] (I : Type u) [Finite I] : TwoVect.{u,u+1} k :=
  of k (GradedVec k I) (GradedVec.semisimple k)

@[simp] theorem rank_graded (k : Type u) [Field k] (I : Type u) [Finite I] :
    rank (graded k I) = Nat.card I :=
  Nat.card_congr (GradedVec.simpleClassEquiv k (G := I)).symm

variable {k : Type u} [Field k] (X Y Z : TwoVect.{u,u+1} k)

/-- A finite numbering in the universe of the hom spaces. -/
def labels : simpleLabels.{u} X ≃ SimpleClass X := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := X)
  letI := Fintype.ofFinite (SimpleClass X)
  exact Equiv.ulift.trans (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm

/-- The graded model. It realizes the Deligne product whenever the two
sources are split, as proved in `deligneOfSplit`. -/
def tensor : TwoVect.{u,u+1} k := graded k (simpleLabels.{u} X × simpleLabels.{u} Y)

@[simp] theorem rank_tensor : rank (tensor X Y) = rank X * rank Y := by
  rw [tensor, rank_graded, Nat.card_prod, Nat.card_congr (labels X), Nat.card_congr (labels Y)]
  rfl

/-- The universal exterior tensor product with a split source in each variable. -/
def deligneOfSplit (sx : IsSplit k X) (sy : IsSplit k Y) :
    DeligneTensorProduct.{u,u+1} k X Y (tensor X Y) :=
  ofSplitSemisimple (labels X) (labels Y) sx sy X.semisimple Y.semisimple

variable [IsAlgClosed k]

/-- Over an algebraically closed field, any pair of objects admits a Deligne product. -/
def deligne : DeligneTensorProduct.{u,u+1} k X Y (tensor X Y) :=
  deligneOfSplit X Y (split_of_isAlgClosed X k) (split_of_isAlgClosed Y k)

/-- The equivalence on hom categories is restriction along the exterior product. -/
def tensorHomEquivalence :
    (tensor X Y ⟶ Z) ≌ RightExactBilinearFunctor k X Y Z :=
  (deligne X Y).equivalence

variable {X Y} {X' Y' : TwoVect.{u,u+1} k}

/-- Tensor a pair of 1-cells by extending their action on exterior products. -/
def tensorHom (F : X ⟶ X') (G : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  (deligne X Y).mapFunctors (deligne X' Y') F G

/-- The induced 1-cell acts as `F(x) ⊠ G(y)` on pure tensors. -/
def tensorHomIso (F : X ⟶ X') (G : Y ⟶ Y') :
    (deligne X Y).tensor.obj ⋙ (tensorHom F G).obj ≅
      F.obj.prod G.obj ⋙ (deligne X' Y').tensor.obj :=
  (deligne X Y).mapFunctorsIso (deligne X' Y') F G

end CatLib.TwoCategory.TwoVect
