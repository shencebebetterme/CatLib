/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:27:29 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.ForgetFinite
public import CatLib.HopfAlgebra.FiniteModuleRep.Cofree

/-! # The cofree representation on a finite-dimensional vector space

This is the right adjoint to the forgetful functor. Its specialization
to the tensor unit will give the coregular central coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
local notation "U" => forgetFinite k H

/-- Functions on the algebra with action by precomposition with right multiplication. -/
def coinduced (V : FGModuleCat.{u} k) : FiniteModuleRep k H where
  V := ModuleCat.of k (H →ₗ[k] V)
  ρ := {
    toFun a := LinearMap.lcomp k V (LinearMap.mulRight k a)
    map_zero' := by ext f x; simp
    map_one' := by ext f x; simp
    map_add' := by intros; ext f x; simp [mul_add]
    map_mul' := by intros; ext f x; simp [mul_assoc]
    commutes' := by intro r; ext f x; simp [Algebra.algebraMap_eq_smul_one] }

@[simp]
theorem coinduced_ρ_apply (V : FGModuleCat.{u} k) (a : H) (f : H →ₗ[k] V) (x : H) :
    (show H →ₗ[k] V from (coinduced k H V).ρ a f) x = f (x * a) := rfl

variable (X : FiniteModuleRep k H) (V : FGModuleCat.{u} k)

/-- The adjunction bijection with inverse given by evaluation at one. -/
def coinducedEquiv : ((U).obj X ⟶ V) ≃ (X ⟶ coinduced k H V) where
  toFun f := {
    hom := ModuleCat.ofHom {
      toFun := fun x => f.hom.hom.comp (X.ρ.toLinearMap.flip x)
      map_add' := by intro x y; rw [map_add, LinearMap.comp_add]
      map_smul' := by intro c x; rw [map_smul, LinearMap.comp_smul]; rfl }
    comm a x := by
      apply LinearMap.ext
      intro b
      change f.hom.hom (X.ρ b (X.ρ a x)) = f.hom.hom (X.ρ (b * a) x)
      rw [map_mul]
      rfl }
  invFun f := FGModuleCat.ofHom
    ((LinearMap.applyₗ (R := k) (1 : H)) ∘ₗ f.hom.hom : X.V →ₗ[k] V)
  left_inv f := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    ext x
    change f.hom.hom (X.ρ 1 x) = f.hom.hom x
    rw [map_one, Module.End.one_apply]
  right_inv f := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro a
    change (show H →ₗ[k] V from f.hom.hom (X.ρ a x)) 1 = (show H →ₗ[k] V from f.hom.hom x) a
    rw [f.comm]
    change (show H →ₗ[k] V from f.hom.hom x) (1 * a) = _
    rw [one_mul]

/-- The forgetful functor is left adjoint to coinduction. -/
def cofreeAdjunction : Σ R : FGModuleCat.{u} k ⥤ FiniteModuleRep k H, U ⊣ R := by
  have natural (X Y : FiniteModuleRep k H) (V : FGModuleCat.{u} k)
      (f : X ⟶ Y) (g : (U).obj Y ⟶ V) :
      coinducedEquiv k H X V ((U).map f ≫ g) = f ≫ coinducedEquiv k H Y V g := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro a
    exact congrArg g.hom.hom (f.comm a x)
  exact ⟨Adjunction.rightAdjointOfEquiv (coinducedEquiv k H) natural,
    Adjunction.adjunctionOfEquivRight (coinducedEquiv k H) natural⟩

@[simp]
theorem cofreeAdjunction_counit (f : H →ₗ[k] V) :
    ((cofreeAdjunction k H).2.counit.app V).hom.hom f = f 1 := rfl

end CatLib.FiniteModuleRep
