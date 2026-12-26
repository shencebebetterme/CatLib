/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:17:40 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.PowerAlgebra

/-! # The trivial-coefficient cochain spaces (FGS (64) and (67))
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
local notation "Z" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "P" => finiteRelative k (forgetFinite k H)
local notation "R₁" => RelativeCenter (forgetFinite k H)
local notation "p₀" => fiberTest k H
local notation "J₀" => FiniteModuleRep.unit k H
local notation "J₁" => 𝟙_ (Z)
local notation "J₂" => 𝟙_ (R₁)
local notation "B" => powerAlgebra k H
local notation "C₀" => fun n => Subalgebra.centralizer k (Set.range (diagonal k H n))
local notation "A₀" => fun n => adjointPower k H n (J₀)
local notation "J₃" => Sigma.fst (J₂)
local notation "C₁" => Bar.term k (J₁) (J₁)
local notation "C₂" => Bar.term k (J₂) (J₂)
variable (n : ℕ)

/-- The formula for the action before FGS (64). -/
theorem adjointCoordinates_action (x : (A₀ n).V) {ι : Type*} (b : H) (r : Repr k b ι) :
    adjointCoordinates k H n ((A₀ n).ρ b x) = ∑ i ∈ r.index,
      diagonal k H n (r.left i) * adjointCoordinates k H n x *
        diagonal k H n (antipode k (r.right i)) :=
  (adjoint_conjugation k H n).action x b r

/-- Evaluation at the tensor of regular generators has precisely the
centralizer of the iterated coproduct as its image. -/
def centralizerEquiv : C₁ n ≃ₗ[k] C₀ n :=
  (psi k H (J₁) (J₁) n).trans (adjoint_conjugation k H n).centralizerEquiv

theorem centralizerEquiv_apply (f : C₁ n) :
    (centralizerEquiv k H n f).val =
      powerCoordinates k H n (psiMap k H (J₁) (J₁) n f (1 : k)) := rfl


/-- Evaluation at one in the category of finite vector spaces. -/
def evalOne (k : Type u) [Field k] (W : FGModuleCat.{u} k) :
    (𝟙_ (FGModuleCat.{u} k) ⟶ W) ≃ₗ[k] W :=
  (show (𝟙_ (FGModuleCat.{u} k) ⟶ W) ≃ₗ[k] (k →ₗ[k] W) from
    { toFun := fun f => f.hom.hom
      invFun := fun g => ObjectProperty.homMk (ModuleCat.ofHom g)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).trans (LinearMap.ringLmapEquivSelf k k W)

/-- The forgetful functor has no intertwining constraint. -/
def fiberTensors : C₂ n ≃ₗ[k] B n :=
  (Bar.comparison k (P) n (J₂) (J₂)).symm.trans <|
    ((p₀).readLinear n (J₂) (J₂)).trans <|
      (evalOne k ((p₀).iterate n (J₃))).trans <|
        ((p₀).coordinates n (J₃)).trans (powerCoordinates k H n)

theorem fiberTensors_apply (f : Bar.source (P) n (J₂) ⟶ J₂) :
    fiberTensors k H n (Bar.comparison k (P) n (J₂) (J₂) f) =
      powerCoordinates k H n ((p₀).value n (J₂) (J₂) f (1 : k)) := by
  unfold fiberTensors
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

end CatLib.DavydovYetter.Hopf
