/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:50:32 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Presentation
public import CatLib.HopfAlgebra.ModuleFiberEnd

/-! # Source and target of the reconstructed algebra -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v
open scoped ModuleCat
variable (k R A : Type u) [Field k] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
namespace Presentation
variable {k R A} (p : Presentation k R A)
local notation "F" => p.U ⋙ vector k R

def action : A ≃ₐ[k] End (F) :=
  (moduleFiberEndAlgEquiv k A).trans (endAlgEquivOfIso k p.i)

theorem intertwine (a : A) (X : FGModuleCat.{u} A) :
    p.i.hom.app X ≫ (p.action a).asHom.app X =
      (moduleFiberAction k A a).asHom.app X ≫ p.i.hom.app X := by
  change _ ≫ p.i.inv.app X ≫ _ ≫ p.i.hom.app X = _
  rw [Iso.hom_inv_id_app_assoc]
  rfl

def leftAction : R →ₐ[k] End (F) where
  toFun r := .of (Functor.whiskerLeft (p.U ⋙ FiniteBimodule.forget k R)
    (moduleFiberAction k R r).asHom)
  map_add' r s := by
    apply End.ext
    ext X x
    change (p.U.obj X).V at x
    exact add_smul r s x
  map_mul' r s := by
    apply End.ext
    ext X x
    change (p.U.obj X).V at x
    exact mul_smul r s x
  map_one' := by
    apply End.ext
    ext X x
    change (p.U.obj X).V at x
    exact one_smul R x
  map_zero' := by
    apply End.ext
    ext X x
    change (p.U.obj X).V at x
    exact zero_smul R x
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one (A := End (F))]
    rfl

def rightEnd (r : Rᵐᵒᵖ) : End (F) := .of {
  app := fun X => (moduleFiber k R).map ((p.U.obj X).action r).asHom
  naturality := fun X Y f => by
    change (moduleFiber k R).map (p.U.map f).hom ≫ _ = _ ≫
      (moduleFiber k R).map (p.U.map f).hom
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,(p.U.map f).comm] }

def rightAction : Rᵐᵒᵖ →ₐ[k] End (F) where
  toFun := p.rightEnd
  map_add' r s := by
    apply End.ext
    apply NatTrans.ext
    funext X
    change (moduleFiber k R).map ((p.U.obj X).action (r+s)).asHom = _
    rw [map_add,End.add_asHom,Functor.map_add]
    rfl
  map_mul' r s := by
    apply End.ext
    apply NatTrans.ext
    funext X
    change (moduleFiber k R).map ((p.U.obj X).action (r*s)).asHom = _
    rw [map_mul,End.mul_asHom,CategoryTheory.Functor.map_comp]
    rfl
  map_one' := by
    apply End.ext
    apply NatTrans.ext
    funext X
    change (moduleFiber k R).map ((p.U.obj X).action 1).asHom = _
    rw [map_one,End.one_asHom,CategoryTheory.Functor.map_id]
    rfl
  map_zero' := by
    apply End.ext
    apply NatTrans.ext
    funext X
    change (moduleFiber k R).map ((p.U.obj X).action 0).asHom = _
    rw [map_zero,End.zero_asHom,Functor.map_zero]
    rfl
  commutes' r := by
    apply End.ext
    apply NatTrans.ext
    funext X
    change (moduleFiber k R).map ((p.U.obj X).action (algebraMap k Rᵐᵒᵖ r)).asHom = _
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,End.smul_asHom,End.one_asHom,
      Functor.map_smul,CategoryTheory.Functor.map_id,Algebra.algebraMap_eq_smul_one]
    rfl

def source : R →ₐ[k] A := p.action.symm.toAlgHom.comp p.leftAction
def target : Rᵐᵒᵖ →ₐ[k] A := p.action.symm.toAlgHom.comp p.rightAction

theorem action_source (r : R) : p.action (p.source r) = p.leftAction r :=
  p.action.apply_symm_apply _

theorem action_target (r : Rᵐᵒᵖ) : p.action (p.target r) = p.rightAction r :=
  p.action.apply_symm_apply _

theorem commute (r : R) (s : Rᵐᵒᵖ) : Commute (p.source r) (p.target s) := by
  apply p.action.injective
  rw [map_mul,map_mul,action_source,action_target]
  apply End.ext
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (p.U.obj X).V at x
  exact (map_smul (((p.U.obj X).action s).asHom.hom.hom) r x).symm


open scoped TensorProduct

def enveloping : R ⊗[k] Rᵐᵒᵖ →ₐ[k] A :=
  Algebra.TensorProduct.lift p.source p.target p.commute

theorem enveloping_apply (r : R) (s : Rᵐᵒᵖ) :
    p.enveloping (r ⊗ₜ[k] s) = p.source r * p.target s := by
  rw [enveloping,Algebra.TensorProduct.lift_tmul]

/-- The underlying vectors in the restriction of an A-module. -/
def coord (X : FGModuleCat.{u} A) : X ≃+ (p.U.obj X).V :=
  (p.i.app X).toLinearEquiv.toAddEquiv

theorem coord_source (X : FGModuleCat.{u} A) (r : R) (x : X) :
    p.coord X (p.source r • x) = r • p.coord X x := by
  have h := p.intertwine (p.source r) X
  rw [action_source] at h
  exact congrArg (fun f : (moduleFiber k A).obj X ⟶ (F).obj X => f.hom x) h.symm

theorem coord_target (X : FGModuleCat.{u} A) (s : Rᵐᵒᵖ) (x : X) :
    p.coord X (p.target s • x) = ((p.U.obj X).action s).asHom.hom.hom (p.coord X x) := by
  have h := p.intertwine (p.target s) X
  rw [action_target] at h
  exact congrArg (fun f : (moduleFiber k A).obj X ⟶ (F).obj X => f.hom x) h.symm

theorem coord_map {X Y : FGModuleCat.{u} A} (f : X ⟶ Y) (x : X) :
    p.coord Y (f.hom.hom x) = (p.U.map f).hom.hom.hom (p.coord X x) :=
  congrArg (fun h : (moduleFiber k A).obj X ⟶ (F).obj Y => h.hom x) (p.i.hom.naturality f)

end Presentation
end CatLib.HopfAlgebroid
