/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:46:16 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.BraidedLift
public import CatLib.FusionCategory.MugerDecomposition

/-! # Müger decomposition for the componentwise braided Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C) (nd : IsMugerNondegenerate S.Category)

/-- EGNO 8.21.4(i). Multiplication from a nondegenerate fusion subcategory and its
Müger centralizer gives a linear braided equivalence for the componentwise product braiding. -/
def mugerBraidedEquivalence : LinearBraidedEquivalence k (FusionProduct k S.Category S.centralizer.Category) C := by
  let T := ofFusion k S.Category S.centralizer.Category
  let H := S.multiplicationBilinear
  letI : H.obj.Braided := S.multiplicationBraided
  letI : (T.lift H).obj.IsEquivalence := S.isEquivalence_multiplicationLift nd T
  exact { equiv := (T.lift H).obj.asEquivalence
          braided := braidedLift H
          additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift H).property.1
          linear := (T.lift H).property.2 }

/-- On an exterior tensor product the equivalence is the ambient tensor multiplication,
naturally in both factors. -/
def mugerBraidedEquivalenceExterior :
    (ofFusion k S.Category S.centralizer.Category).tensor.obj ⋙ (S.mugerBraidedEquivalence nd).equiv.functor ≅
      S.multiplication :=
  (ofFusion k S.Category S.centralizer.Category).liftIso S.multiplicationBilinear

end CatLib.ClosedSimpleClasses

