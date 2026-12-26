/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:47:20 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularModels
public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleCoaction
public import CatLib.TensorCategory.DavydovYetter.Hopf.Induction
public import CatLib.CategoryTheory.Homological.Relative.ChangeUnit

/-! # Regular coordinates in the double-module presentation
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
open YetterDrinfeld
local notation "C" => FiniteModuleRep k H
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "V₀" => FiniteModuleRep.forget k H
local notation "D₀" => FiniteModuleRep k (reconstructed k H)
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "a" => inductionAdjunction k H

theorem doubleCoaction_natural {X X' : D₀} (f : X ⟶ X') (x : X.V) :
    f.hom.hom.lTensor H ((doubleCoaction k H X).coact x) =
      (doubleCoaction k H X').coact (f.hom.hom x) := by
  apply contractLeft_ext
  intro p
  rw [contractLeft_lTensor]
  change f.hom.hom (contractLeft X.V p (doubleCoefficient k H X x)) =
    contractLeft X'.V p (doubleCoefficient k H X' _)
  rw [doubleCoefficient_contract, doubleCoefficient_contract, f.comm]

theorem induction_unit (X : C) (x : X.V) :
    ((a).unit.app X).hom.hom x = ((T).unit X).hom.hom x := by
  rw [inductionAdjunction, CatLib.Bar.transported_unit]
  rfl

/-- Use the induction–restriction adjunction itself, so a bar
cochain is a morphism of double modules. -/
def doubleTest : RegularTest H (a) (V₀) where
  coaction X := doubleCoaction k H X
  natural f := doubleCoaction_natural k H f
  ad := adjoint k H
  split W := LinearEquiv.refl k (H ⊗[k] W.V)
  transpose X W :=
    (((doubleForget k H).app ((T).free.obj X)).homCongr (Iso.refl W)).trans
      ((identityTest k H).transpose X W)
  evaluate X W f x := by
    let g := ((doubleForget k H).app ((T).free.obj X)).inv ≫ f ≫ 𝟙 W
    refine ((identityTest k H).evaluate X W g x).trans ?_
    change f.hom.hom.lTensor H (coefficient k H ((Y).obj ((T).free.obj X))
      (((T).unit X).hom.hom x)) =
      f.hom.hom.lTensor H ((doubleCoaction k H ((F).obj ((T).free.obj X))).coact
        (((a).unit.app X).hom.hom x))
    erw [induction_unit, doubleCoaction_central]

end CatLib.DavydovYetter.Hopf
