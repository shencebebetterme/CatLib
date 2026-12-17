/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:12:02 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra.Basic
public import CatLib.TensorCategory.Module.RelativeDeligne

/-! # The universal balanced product in 2Vect

For a right and a left module, a relative tensor product in 2Vect is
a finite semisimple model of the relative Deligne product. Its exterior
1-cell is `M ⊠ N ⟶ M ⊠_B N`. We construct the balance on pure tensors,
the hom equivalence including balanced transformations, factorization by
a 2-cell in 2Vect, and comparison by a bicategorical equivalence. See
Douglas–Schommer-Pries–Snyder, *The balanced tensor product of module
categories*, Definitions 3.1–3.2.

The model is data. Existence of a finite semisimple model is a separate
question. In particular the regular right factor always admits one for
an internal right action, as proved in the unit construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k]

/-- A finite semisimple model of the relative Deligne product over `B`. -/
structure RelativeProduct (B M N : TwoVect.{u,u+1} k) [MonoidalCategory B.carrier]
    [MonoidalRightAction B.carrier M.carrier] [MonoidalLeftAction B.carrier N.carrier] where
  space : TwoVect.{u,u+1} k
  model : RelativeDeligneTensorProduct.{u,u+1} (C := B.carrier) (M := M.carrier)
    (N := N.carrier) (P := space.carrier) k

namespace RelativeProduct

variable {B M N : TwoVect.{u,u+1} k} [MonoidalCategory B.carrier]
    [MonoidalRightAction B.carrier M.carrier] [MonoidalLeftAction B.carrier N.carrier]
    (T : RelativeProduct B M N) {Z : TwoVect.{u,u+1} k}

/-- Restriction along the balanced exterior functor gives an equivalence
on hom categories, with balanced transformations as arrows in the target. -/
def homEquivalence (Z : TwoVect.{u,u+1} k) :
    (T.space ⟶ Z) ≌ RightExactBalancedFunctor B.carrier M.carrier N.carrier Z.carrier k :=
  let := T.model.universal Z.carrier
  (relativeDeligneRestriction Z.carrier k T.model.tensor).asEquivalence

/-- Any balanced natural transformation of restrictions extends to a
unique 2-cell on the relative product. -/
theorem existsUnique_cell {F G : T.space ⟶ Z}
    (η : (T.homEquivalence Z).functor.obj F ⟶ (T.homEquivalence Z).functor.obj G) :
    ∃! θ : F ⟶ G, (T.homEquivalence Z).functor.map θ = η := by
  let H := (T.homEquivalence Z).fullyFaithfulFunctor
  exact ⟨H.preimage η, H.map_preimage η,
    fun θ h => H.map_injective (h.trans (H.map_preimage η).symm)⟩

/-- The universal factorization of a balanced functor. -/
def lift (F : RightExactBalancedFunctor B.carrier M.carrier N.carrier Z.carrier k) :
    T.space ⟶ Z := T.model.lift F

/-- The comparison on exterior pairs preserves the balancing. -/
def liftIso (F : RightExactBalancedFunctor B.carrier M.carrier N.carrier Z.carrier k) :
    T.model.tensor.obj.postcompose (T.lift F).obj ≅ F.obj :=
  T.model.liftIso F

/-- Two finite semisimple models are equivalent as objects of 2Vect. -/
def comparison (U : RelativeProduct B M N) : Bicategory.Equivalence T.space U.space := by
  let : (T.model.comparison U.model).functor.Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (T.model.lift U.model.tensor).property.1
  exact TwoVect.ofEquivalence (T.model.comparison U.model)

variable [IsAlgClosed k]

/-- The balanced exterior functor extends to a 1-cell out of the ordinary
Deligne product. -/
def exterior : tensor M N ⟶ T.space :=
  (deligne M N).lift ⟨T.model.tensor.obj.toFunctor, T.model.tensor.property⟩

/-- Its restriction computes the chosen balanced bifunctor. -/
def exteriorIso : (deligne M N).tensor.obj ⋙ T.exterior.obj ≅ T.model.tensor.obj.toFunctor :=
  (deligne M N).liftIso ⟨T.model.tensor.obj.toFunctor, T.model.tensor.property⟩

/-- Move an object of `B` from one factor of a pure tensor to the other. -/
def balance (m : M) (b : B) (n : N) :
    T.exterior.obj.obj ((deligne M N).tensor.obj.obj (m ⊙ᵣ b, n)) ≅
      T.exterior.obj.obj ((deligne M N).tensor.obj.obj (m, b ⊙ₗ n)) :=
  T.exteriorIso.app (m ⊙ᵣ b, n) ≪≫ T.model.tensor.obj.balance m b n ≪≫
    (T.exteriorIso.app (m, b ⊙ₗ n)).symm

/-- An ordinary Deligne 1-cell whose restriction is balanced factors
through the balanced exterior 1-cell, by an invertible 2-cell in 2Vect. -/
def factor (G : tensor M N ⟶ Z)
    (F : RightExactBalancedFunctor B.carrier M.carrier N.carrier Z.carrier k)
    (e : (onPairs G).obj ≅ F.obj.toFunctor) :
    T.exterior ≫ T.lift F ≅ G := by
  let E := tensorHomEquivalence M N Z
  let a : (deligne M N).tensor.obj ⋙ (T.exterior ≫ T.lift F).obj ≅ (onPairs G).obj :=
    (Functor.associator (deligne M N).tensor.obj T.exterior.obj (T.lift F).obj).symm ≪≫
      Functor.isoWhiskerRight T.exteriorIso (T.lift F).obj ≪≫
      BalancedBifunctor.forget.mapIso (T.liftIso F) ≪≫ e.symm
  exact E.fullyFaithfulFunctor.preimageIso (ObjectProperty.isoMk _ a)

/-- Comparison carries one exterior 1-cell to the other. -/
def comparisonExterior (U : RelativeProduct B M N) :
    T.exterior ≫ (T.comparison U).hom ≅ U.exterior :=
  T.factor U.exterior U.model.tensor U.exteriorIso

end RelativeProduct
end CatLib.TwoCategory.TwoVect
