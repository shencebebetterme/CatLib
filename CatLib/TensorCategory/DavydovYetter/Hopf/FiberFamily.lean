/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:41:32 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.AdjointFamily

/-! # One regular test for a vector-space-valued family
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
local notation "U" => forgetFinite k H

variable (X W : FGModuleCat.{u} k)
local notation "N" => HopfDouble.Family ((U) ⋙ tensorLeft X) (U) W

/-- Regular evaluation when the target category consists of vector spaces. -/
def fiberGenerator (f : N) : X →ₗ[k] H ⊗[k] W :=
  (f.app (L)).hom.hom ∘ₗ (TensorProduct.mk k X H).flip 1

theorem fiberGenerator_orbit (f : N) (S : C) (x : X) (s : S.V) :
    (f.app S).hom.hom (x ⊗ₜ[k] s) = (S.eval s).rTensor W (fiberGenerator k H X W f x) := by
  let g := (regularHomEquiv k H S).symm s
  have h := congrArg (fun a : X ⊗ (U).obj (L) ⟶ (U).obj S ⊗ W =>
    a.hom.hom (x ⊗ₜ[k] (1 : H))) (f.naturality g)
  change (f.app S).hom.hom (x ⊗ₜ[k] S.ρ 1 s) = _ at h
  rw [map_one] at h
  exact h

/-- The right adjoint to the centralizer now just tensors with H. -/
abbrev fiberAdjoint := FGModuleCat.of k (H ⊗[k] W)

def fiberFamily (p : X ⟶ fiberAdjoint k H W) : N where
  app S := InducedCategory.homMk (ModuleCat.ofHom (coefficientAction k H (W := W) p.hom.hom S))
  naturality _ _ g := InducedCategory.hom_ext (ModuleCat.hom_ext (TensorProduct.ext'
    (coefficientAction_natural k H (W := W) p.hom.hom g)))

def fiberGeneratorEquiv : (N) ≃ (X ⟶ fiberAdjoint k H W) where
  toFun f := InducedCategory.homMk (ModuleCat.ofHom (fiberGenerator k H X W f))
  invFun := fiberFamily k H X W
  left_inv f := NatTrans.ext (funext fun S => InducedCategory.hom_ext
    (ModuleCat.hom_ext (TensorProduct.ext' fun x s => (fiberGenerator_orbit k H X W f S x s).symm)))
  right_inv p := InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext
    (coefficientAction_regular k H (W := W) p.hom.hom)))

end CatLib.DavydovYetter.Hopf
