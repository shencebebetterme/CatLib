/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:36:25 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleRepresentation
public import CatLib.TensorCategory.DavydovYetter.Hopf.Pairing
public import CatLib.HopfAlgebra.LeftCoactionSubquotient

/-! # The left coaction of a double module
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
local notation "X₀" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "Y" => Bar.centralPush (forgetFinite k H)

local notation "j" => ofReverse k H
variable (X : FiniteModuleRep k (reconstructed k H))

/-- A basis-independent construction using restriction to the opposite
convolution algebra. -/
def doubleCoefficient : X.V →ₗ[k] H ⊗[k] X.V :=
  let p : Module.Dual k H →ₗ[k] A := (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap
  (pairing k H X.V).symm.toLinearMap.comp
    ((X.ρ.comp (j)).toLinearMap.comp p).flip

theorem doubleCoefficient_contract (f : Module.Dual k H) (x : X.V) :
    contractLeft X.V f (doubleCoefficient k H X x) = X.ρ ((j) (toConv f)) x := by
  rw [doubleCoefficient, LinearMap.comp_apply, LinearEquiv.coe_coe, pairing_symm]
  rfl

def doubleCoaction : LeftCoaction k H X.V :=
  LeftCoaction.ofCoeffs (doubleCoefficient k H X) (by
    intro x
    rw [doubleCoefficient_contract]
    change X.ρ ((j) 1) x = x
    rw [map_one, map_one, Module.End.one_apply]) (by
    intro f g x
    rw [doubleCoefficient_contract, doubleCoefficient_contract, doubleCoefficient_contract,
      ← Module.End.mul_apply, ← map_mul, ← map_mul]
    exact congrArg (fun p : A => X.ρ ((j) p) x)
      (WithConv.ext (LinearMap.ext fun h => reverse_mul k H (toConv g) (toConv f) h)))

/-- FGS (59) for any basis of the Hopf algebra. -/
theorem doubleCoaction_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (x : X.V) :
    (doubleCoaction k H X).coact x = ∑ i, b i ⊗ₜ[k] X.ρ ((j) (toConv (b.coord i))) x := by
  change doubleCoefficient k H X x = _
  refine (pairing_basis k H X.V b _).trans ?_
  simp only [doubleCoefficient_contract]

/-- Under the center equivalence this is evaluation of the half-braiding
on the regular representation at its unit. -/
theorem doubleCoaction_central (Z : X₀) (x : Z.1.V) :
    (doubleCoaction k H ((F).obj Z)).coact x = coefficient k H ((Y).obj Z) x := by
  apply contractLeft_ext
  intro f
  exact (doubleCoefficient_contract k H ((F).obj Z) f x).trans
    ((double_f k H Z (toConv f) x).trans (dualAction_apply k H _ _ _))

end CatLib.DavydovYetter.Hopf
