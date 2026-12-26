/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:55:50 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.BarWord
public import CatLib.TensorCategory.DavydovYetter.Hopf.Psi

/-! # The map from bar cochains to tensors for double modules

The counit on the outer dual factor is inserted by the induction
adjunction, with no sign change.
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
local notation "A" => ReverseDual k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "j" => ofReverse k H
local notation "res" => CategoryTheory.Functor.obj (V)
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "Ind" => inductionFunctor k H
local notation "G" => (V) ⋙ (Ind)
local notation "a" => inductionAdjunction k H
local notation "R" => CatLib.Bar.term (G)
local notation "d₀" => doubleTest k H
variable (X W : FiniteModuleRep k (reconstructed k H))

/-- FGS (70), oriented from the bar resolution to intertwining tensors. -/
def gammaInv (n : ℕ) : (R (n+1) X ⟶ W) ≃ₗ[k]
    (res X ⟶ adjointPower k H n (res W)) :=
  (d₀).readLinear n X W

/-- The tensor-valued map on underlying spaces. -/
def gammaMap (n : ℕ) : (R (n+1) X ⟶ W) →ₗ[k] X.V →ₗ[k] tensorPower H n W.V :=
  (d₀).valueLinear n X W

theorem gamma_zero (f : R 1 X ⟶ W) (x : X.V) :
    gammaMap k H X W 0 f x = f.hom.hom (((a).unit.app (res X)).hom.hom x) :=
  (d₀).value_zero X W f x

/-- The first tensor slot tests the last dual factor. -/
theorem gamma_contract (n : ℕ) (f : R (n+2) X ⟶ W) (x : X.V) (p : Module.Dual k H) :
    contractLeft (tensorPower H n W.V) p (gammaMap k H X W (n+1) f x) =
      gammaMap k H ((G).obj X) W n f (insertDual k H X (toConv p) x) := by
  have h : gammaMap k H X W (n+1) f x =
      (gammaMap k H ((G).obj X) W n f).lTensor H
        (doubleCoefficient k H ((G).obj X) (((a).unit.app (res X)).hom.hom x)) :=
    (d₀).value_succ n X W f x
  rw [h, contractLeft_lTensor, doubleCoefficient_contract]
  rfl

end CatLib.DavydovYetter.Hopf
