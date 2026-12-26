/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:40:57 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.CoadjointFamily
public import CatLib.HopfAlgebra.FiniteModuleRep.CoefficientAction

/-! # One regular test for an intertwining family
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
local notation "J" => adjoint k H

variable (X W : FiniteModuleRep k H)
local notation "N" => HopfDouble.Family (𝟭 (C) ⋙ tensorLeft X) (𝟭 (C)) W

/-- Evaluation of a one-variable family at the regular generator. -/
def generator (f : N) : X.V →ₗ[k] H ⊗[k] W.V :=
  (f.app (L)).hom.hom ∘ₗ (TensorProduct.mk k X.V H).flip 1

theorem generator_orbit (f : N) (S : C) (x : X.V) (s : S.V) :
    (f.app S).hom.hom (x ⊗ₜ[k] s) = (S.eval s).rTensor W.V (generator k H X W f x) := by
  let g := (regularHomEquiv k H S).symm s
  have h := congrArg (fun a : X ⊗ (L) ⟶ S ⊗ W => a.hom.hom (x ⊗ₜ[k] (1 : H)))
    (f.naturality g)
  change (f.app S).hom.hom (x ⊗ₜ[k] S.ρ 1 s) = _ at h
  rw [map_one] at h
  exact h

/-- The equivariance computation in FGS (63), with one variable. -/
def generatorHom (f : N) : X ⟶ (J) W where
  hom := ModuleCat.ofHom (generator k H X W f)
  comm := by
    apply (adjoint_comm_iff k H W X (generator k H X W f)).mpr
    intro x
    apply LinearMap.ext
    intro h
    let r := ℛ k h
    rw [rightConv_apply k H _ _ h r]
    refine Eq.trans ?_ ((f.app (L)).comm h (x ⊗ₜ[k] (1 : H)))
    change _ = (f.app (L)).hom.hom ((tensor X (L)).ρ h _)
    rw [tensor_ρ_apply_tmul, ← r.eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.map_tmul, eval_apply, eval_apply, regular_ρ_apply, mul_one,
      generator_orbit]
    rfl

/-- The inverse acts by the first component of the tensor. -/
def generatorFamily (p : X ⟶ (J) W) : N where
  app S := ⟨ModuleCat.ofHom (coefficientAction k H (W := W.V) p.hom.hom S),
    coefficientAction_comm k H X W p S⟩
  naturality _ _ g := FiniteModuleRep.hom_ext (ModuleCat.hom_ext (TensorProduct.ext'
    (coefficientAction_natural k H (W := W.V) p.hom.hom g)))

def generatorEquiv : (N) ≃ (X ⟶ (J) W) where
  toFun := generatorHom k H X W
  invFun := generatorFamily k H X W
  left_inv f := NatTrans.ext (funext fun S => FiniteModuleRep.hom_ext
    (ModuleCat.hom_ext (TensorProduct.ext' fun x s => (generator_orbit k H X W f S x s).symm)))
  right_inv p := FiniteModuleRep.hom_ext (ModuleCat.hom_ext (LinearMap.ext
    (coefficientAction_regular k H (W := W.V) p.hom.hom)))

end CatLib.DavydovYetter.Hopf
