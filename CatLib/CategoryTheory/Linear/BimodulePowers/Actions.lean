/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:13:21 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Scalars
public import CatLib.TensorCategory.Center.Bimodule.FreeProduct
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.Algebra.Category.ModuleCat.Abelian


/-! # Actions on the elements of a bimodule

We work in the native category of internal bimodules in k-modules.
The two ground actions agree by construction. No flatness assumption
on the algebra is made.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

variable (k R)

abbrev ground := ModuleCat.{u} k

abbrev object := ModuleCat.of k R

scoped instance : MonObj (object k R) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k R)

/-- All k-central R-bimodules. -/
abbrev Modules := BimoduleCenter.Modules (object k R)

variable {k R}
variable (M : Modules k R)

def left : R →ₗ[k] M.X →ₗ[k] M.X := TensorProduct.curry M.actLeft.hom

def right : R →ₗ[k] M.X →ₗ[k] M.X := (TensorProduct.curry M.actRight.hom).flip

theorem left_one (m : M.X) : left M 1 m = m := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom M.one_actLeft) ((1 : k) ⊗ₜ[k] m)
  rw [← map_one (algebraMap k R)]
  exact e.trans (one_smul k m)

theorem right_one (m : M.X) : right M 1 m = m := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom M.actRight_one) (m ⊗ₜ[k] (1 : k))
  rw [← map_one (algebraMap k R)]
  exact e.trans (one_smul k m)

theorem left_mul (a b : R) (m : M.X) : left M (a*b) m = left M a (left M b m) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom M.left_assoc) ((a ⊗ₜ[k] b) ⊗ₜ[k] m)

theorem right_mul (a b : R) (m : M.X) : right M (a*b) m = right M b (right M a m) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom M.right_assoc) (m ⊗ₜ[k] (a ⊗ₜ[k] b))

theorem middle (a b : R) (m : M.X) : right M b (left M a m) = left M a (right M b m) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom M.middle_assoc) ((a ⊗ₜ[k] m) ⊗ₜ[k] b)

variable {M} {N : Modules k R}

def underlying (f : M ⟶ N) : M.X →ₗ[k] N.X := f.hom.hom

theorem map_left (f : M ⟶ N) (a : R) (m : M.X) :
    underlying f (left M a m) = left N a (underlying f m) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom f.left_act_hom) (a ⊗ₜ[k] m)

theorem map_right (f : M ⟶ N) (a : R) (m : M.X) :
    underlying f (right M a m) = right N a (underlying f m) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom f.right_act_hom) (m ⊗ₜ[k] a)

theorem hom_ext {f g : M ⟶ N} (h : ∀ x, underlying f x = underlying g x) : f = g :=
  Bimod.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext h))

/-- Bundle a map commuting with both actions. -/
def ofLinear (f : M.X →ₗ[k] N.X)
    (l : ∀ a x, f (left M a x) = left N a (f x))
    (r : ∀ a x, f (right M a x) = right N a (f x)) : M ⟶ N where
  hom := ModuleCat.ofHom f
  left_act_hom := ModuleCat.hom_ext (TensorProduct.ext' l)
  right_act_hom := ModuleCat.hom_ext (TensorProduct.ext' (fun x a => r a x))

theorem underlying_comp {P : Modules k R} (f : M ⟶ N) (g : N ⟶ P) (x : M.X) :
    underlying (f ≫ g) x = underlying g (underlying f x) := rfl

theorem unit_left (a b : R) : left (𝟙_ (Modules k R)) a b = a * b := rfl

theorem unit_right (a b : R) : right (𝟙_ (Modules k R)) a b = b * a := rfl

end CatLib.BimodulePowers
