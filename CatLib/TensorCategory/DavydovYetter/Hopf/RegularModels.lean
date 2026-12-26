/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:46:45 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.FiberFamily
public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularTest

/-! # Regular evaluation for the identity and the forgetful functor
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
local notation "L" => regular k H
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "Y" => Bar.centralPush (forgetFinite k H)
local notation "V₀" => FiniteModuleRep.forget k H

/-- Realize the adjoint action of the identity-functor cochains. -/
def identityTest : RegularTest H (T).adjunction (V₀) where
  coaction X := coaction k H ((Y).obj X)
  natural f := (comm_iff k H ((Y).map f).f).mp ((Y).map f).comm
  ad := adjoint k H
  split W := LinearEquiv.refl k (H ⊗[k] W.V)
  transpose X W := (((T) X).equiv W).trans (generatorEquiv k H X W)
  evaluate X W f x := by
    change f.hom.hom.lTensor H ((((T) X).part.app (L)).hom.hom (x ⊗ₜ[k] (1 : H))) = _
    rw [← (T).unit_crossing]
    rfl

/-- The same generators, now with no equivariance imposed. -/
def fiberTest : RegularTest H (P).adjunction (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) where
  coaction X := coaction k H X
  natural f := (comm_iff k H f.f).mp f.comm
  ad := fiberAdjoint k H
  split W := LinearEquiv.refl k (H ⊗[k] W)
  transpose X W := (((P) X).equiv W).trans (fiberGeneratorEquiv k H X W)
  evaluate X W f x := by
    change f.hom.hom.lTensor H ((((P) X).part.app (L)).hom.hom (x ⊗ₜ[k] (1 : H))) = _
    rw [← (P).unit_crossing]
    rfl

end CatLib.DavydovYetter.Hopf
