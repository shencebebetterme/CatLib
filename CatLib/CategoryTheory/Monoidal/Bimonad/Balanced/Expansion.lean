/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:05:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Enveloping

/-! # Extending a map on one side of the enveloping algebra -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Balanced
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory ModuleEilenbergWatts
open scoped ModuleCat
universe u v
open scoped TensorProduct
open MulOpposite
variable {k R B : Type u} [CommRing k] [Ring R] [Ring B] [Algebra k R] [Algebra k B]
namespace Frame
variable (c : Frame k R B) {M N X : ModuleCat.{u} B}
    (u : M →+ X) (h : ∀ a x, u (c.r a • x) = c.r a • u x)

include h in
theorem scalar (a : k) (x : M) :
    u (algebraMap k B a • x) = algebraMap k B a • u x := by
  have e : c.r (algebraMap k R a) = algebraMap k B a := c.t.commutes a
  rw [← e,h]

section
local instance (Y : ModuleCat.{u} B) : Module k Y := Module.compHom Y (algebraMap k B)

def expandLinear (h : ∀ a x, u (c.r a • x) = c.r a • u x) (x : M) : R ⊗[k] Rᵐᵒᵖ →ₗ[k] X :=
  TensorProduct.lift {
    toFun := fun a => {
      toFun := fun b => c.l a • u (c.l b.unop • x)
      map_add' := by intros; simp [add_smul,smul_add]
      map_smul' := by
        intro t b
        change c.l a • u (c.l (t • b.unop) • x) = algebraMap k B t • (c.l a • u _)
        rw [Algebra.smul_def,map_mul,c.l.commutes,mul_smul,scalar c u h,← mul_smul,← mul_smul,
          Algebra.commutes] }
    map_add' := by intros; ext; simp [add_smul]
    map_smul' := by
      intro t a
      apply LinearMap.ext
      intro b
      change c.l (t • a) • u (c.l b.unop • x) =
        algebraMap k B t • (c.l a • u (c.l b.unop • x))
      rw [Algebra.smul_def,map_mul,c.l.commutes,mul_smul] }

def expand (h : ∀ a x, u (c.r a • x) = c.r a • u x) (x : M) : B →+ X :=
  ((expandLinear c u h x).comp c.e.symm.toLinearMap).toAddMonoidHom
end

theorem expand_prod (x : M) (a b : R) :
    expand c u h x (c.l a * c.r b) = c.l a • u (c.l b • x) := by
  rw [prod]
  unfold expand
  change expandLinear c u h x (c.e.symm (c.e _)) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem expand_one (x : M) : expand c u h x 1 = u x := by
  simpa only [map_one,r_one,mul_one,one_smul] using c.expand_prod u h x 1 1

def extend (h : ∀ a x, u (c.r a • x) = c.r a • u x) : regular B →+ M →+ X :=
  AddMonoidHom.flip {
    toFun := c.expand u h
    map_zero' := by
      ext z
      apply c.induction (P := fun w => c.expand u h 0 w = 0) _ _ z
      · intro x y hx hy
        rw [map_add,hx,hy,add_zero]
      · intro a b
        rw [expand_prod,smul_zero,map_zero,smul_zero]
    map_add' := by
      intro x y
      ext z
      apply c.induction (P := fun w =>
        c.expand u h (x+y) w = c.expand u h x w + c.expand u h y w) _ _ z
      · intro v w hv hw
        rw [map_add,hv,hw,map_add,map_add,add_add_add_comm]
      · intro a b
        rw [expand_prod,expand_prod,expand_prod,smul_add,map_add,smul_add] }

theorem extend_prod (a b : R) (x : M) :
    c.extend u h (c.l a * c.r b) x = c.l a • u (c.l b • x) := c.expand_prod u h x a b

end Frame
end CatLib.Bimonad.Balanced
