/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:13:16 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Bimodule.Basic
public import CatLib.TwoCategory.TwoVect.Bimodule.Relative

/-! # The regular right factor of a relative tensor product

For an internal right action of `B` on `M`, the relative product
`M ⊠_B B` is represented by `M`. The balanced exterior 1-cell agrees
with the given action by an invertible 2-cell. For a bimodule this
product carries both outer actions, including the interchange and
compatibility of the outer lineators with the middle balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A B C M : TwoVect.{u,u+1} k}

namespace InternalRightAction
variable [MonoidalCategory B.carrier] (R : InternalRightAction B M)

/-- Realize the regular right factor by the original module. -/
def regularProduct : letI := R.action; RelativeProduct B M B :=
  letI := R.action
  { space := M
    model := RelativeDeligneTensorProduct.regularRight k B.carrier M.carrier R.bilinear }

/-- The chosen balanced exterior functor is the action on pairs. -/
def regularIso :
    letI := R.action
    R.regularProduct.model.tensor.obj.toFunctor ≅ (onPairs R.act).obj :=
  Functor.currying.counitIso.app (onPairs R.act).obj

/-- The balanced quotient map `M ⊠ B ⟶ M` is the given action up to
an invertible 2-cell. -/
def exteriorIso : letI := R.action; R.regularProduct.exterior ≅ R.act := by
  letI := R.action
  exact (tensorHomEquivalence M B M).fullyFaithfulFunctor.preimageIso
    (ObjectProperty.isoMk _ (R.regularProduct.exteriorIso ≪≫ R.regularIso))

/-- Any model of `M ⊠_B B` is equivalent to `M` by a linear equivalence. -/
def unitor :
    letI := R.action
    ∀ T : RelativeProduct B M B, Bicategory.Equivalence T.space M :=
  letI := R.action
  fun T => T.comparison R.regularProduct

/-- The unitor intertwines the quotient map with the action. -/
def unitorExterior :
    letI := R.action
    ∀ T : RelativeProduct B M B, T.exterior ≫ (R.unitor T).hom ≅ R.act :=
  letI := R.action
  fun T => T.comparisonExterior R.regularProduct ≪≫ R.exteriorIso

end InternalRightAction

namespace InternalBimodule
variable [MonoidalCategory A.carrier] [MonoidalCategory B.carrier]
    [MonoidalCategory C.carrier]

/-- A relative product with coherent left and right outer lineators. -/
structure Product (P : InternalBimodule A B) (Q : InternalBimodule B C) where
  result : InternalBimodule A C
  model : BimoduleTensorProduct.{u,u+1} k A.carrier B.carrier C.carrier
    P.space.carrier Q.space.carrier result.space.carrier

/-- Forgetting the outer lineators retains the balanced universal property. -/
def Product.relative {P : InternalBimodule A B} {Q : InternalBimodule B C}
    (T : Product P Q) : RelativeProduct B P.space Q.space :=
  ⟨T.result.space, T.model.toRelativeDeligneTensorProduct⟩

/-- A regular right factor realizes the unit law including both outer
actions. The outer equivariance on the left is given by interchange. -/
def rightUnit (P : InternalBimodule A B) :
    BimoduleTensorProduct.{u,u+1} k A.carrier B.carrier B.carrier
      P.space.carrier B.carrier P.space.carrier :=
  BimoduleTensorProduct.regularRight k P.right.bilinear

end InternalBimodule
end CatLib.TwoCategory.TwoVect
