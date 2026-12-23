/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:12:52 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction
public import CatLib.HopfAlgebra.QuantumDouble.RegularAction
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # The free module adjunction within finite-dimensional representations -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.FreeAdjunction
open CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
local notation "V" => FiniteModuleRep k k
local notation "C" => FiniteModuleRep k H
local notation "U" => restrict k (Algebra.ofId k H)

theorem scalar (X : FiniteModuleRep k k) (a : k) (x : X.V) :
    X.ρ a x = a • x := DFunLike.congr_fun (X.ρ.commutes a) x

def linear (X Y : FiniteModuleRep k k) : (X.V →ₗ[k] Y.V) ≃ (X ⟶ Y) where
  toFun f := ⟨ModuleCat.ofHom f,fun a x => by rw [scalar,scalar,map_smul]⟩
  invFun f := f.hom.hom
  left_inv _ := rfl
  right_inv _ := rfl

def free (X : FiniteModuleRep k k) : C where
  «V» := ModuleCat.of k (H ⊗[k] X.V)
  ρ := (Module.End.rTensorAlgHom k H X.V).comp (Algebra.lmul k H)

theorem action (X : FiniteModuleRep k k) (a b : H) (x : X.V) :
    (free k H X).ρ a (b ⊗ₜ[k] x) = (a*b) ⊗ₜ[k] x :=
  LinearMap.rTensor_tmul _ _ _ _

variable (X : FiniteModuleRep k k) (Y : FiniteModuleRep k H)

def send (f : X.V →ₗ[k] Y.V) : free k H X ⟶ Y where
  hom := ModuleCat.ofHom (TensorProduct.lift (LinearMap.lcomp k Y.V f ∘ₗ
    Y.ρ.toLinearMap))
  comm a := by
    intro z
    change H ⊗[k] X.V at z
    induction z with
    | tmul b x =>
      rw [action]
      change Y.ρ (a*b) (f x) = Y.ρ a (Y.ρ b (f x))
      rw [map_mul,Module.End.mul_apply]
    | add t s ht hs => rw [map_add,map_add,map_add,map_add,ht,hs]

theorem send_apply (f : X.V →ₗ[k] Y.V) (a : H) (x : X.V) :
    (send k H X Y f).hom.hom (a ⊗ₜ[k] x) = Y.ρ a (f x) := rfl

def equiv : (free k H X ⟶ Y) ≃ (X ⟶ (U).obj Y) where
  toFun g := linear k _ _ (g.hom.hom ∘ₗ TensorProduct.mk k H X.V 1)
  invFun f := send k H X Y f.hom.hom
  left_inv g := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a x
    change Y.ρ a (g.hom.hom ((1 : H) ⊗ₜ[k] x)) = _
    rw [← g.comm,action,mul_one]
    rfl
  right_inv f := by
    apply hom_ext
    apply ModuleCat.hom_ext
    ext x
    change Y.ρ 1 (f.hom.hom x) = _
    rw [map_one,Module.End.one_apply]

def adjunction : Σ F : V ⥤ C, F ⊣ U := by
  have h (X : V) (Y Y' : C) (g : Y ⟶ Y') (f : free k H X ⟶ Y) :
      equiv k H X Y' (f ≫ g) = equiv k H X Y f ≫ (U).map g := rfl
  exact ⟨Adjunction.leftAdjointOfEquiv (equiv k H) h,Adjunction.adjunctionOfEquivLeft (equiv k H) h⟩

theorem unit (x : X.V) :
    ((adjunction k H).2.unit.app X).hom.hom x = (1 : H) ⊗ₜ[k] x := rfl

theorem counit (a : H) (y : Y.V) :
    ((adjunction k H).2.counit.app Y).hom.hom (a ⊗ₜ[k] y) = Y.ρ a y := rfl

end CatLib.FiniteModuleRep.FreeAdjunction
