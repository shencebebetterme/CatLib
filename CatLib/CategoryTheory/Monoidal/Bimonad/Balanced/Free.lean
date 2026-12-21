/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:06:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Expansion

/-! # Tensoring with the regular bimodule frees one side -/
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

theorem extend_left (r : R) (v : regular B) (x : M) :
    c.extend u h (c.l r • v) x = c.l r • c.extend u h v x := by
  change c.extend u h (c.l r * (v : B)) x = _
  induction v using c.induction with
  | add a b ha hb =>
    erw [mul_add,map_add,AddMonoidHom.add_apply,ha,hb,map_add,AddMonoidHom.add_apply,smul_add]
  | pure a b =>
    erw [← mul_assoc,← map_mul,extend_prod,extend_prod,map_mul,mul_smul]

theorem extend_right (r : R) (v : regular B) (x : M) :
    c.extend u h v (c.r r • x) = c.r r • c.extend u h v x := by
  induction v using c.induction with
  | add a b ha hb =>
    erw [map_add,AddMonoidHom.add_apply,ha,hb,AddMonoidHom.add_apply,smul_add]
  | pure a b =>
    erw [extend_prod,extend_prod,← mul_smul,c.commute,mul_smul,h,← mul_smul,c.commute,mul_smul]

theorem extend_balance (r : R) (v : regular B) (x : M) :
    c.extend u h (c.r r • v) x = c.extend u h v (c.l r • x) := by
  change c.extend u h (c.r r * (v : B)) x = _
  induction v using c.induction with
  | add a b ha hb =>
    erw [mul_add,map_add,AddMonoidHom.add_apply,ha,hb,map_add,AddMonoidHom.add_apply]
  | pure a b =>
    erw [← mul_assoc,← c.commute,mul_assoc,← r_mul,extend_prod,extend_prod,map_mul,mul_smul]

variable {c}

theorem Product.free (q : c.Product (regular B) M N) :
    FreeOver c.r (q.pair (1 : B)) := by
  refine ⟨fun r x => q.right r _ x,?_⟩
  intro X g b
  obtain ⟨f,e,w⟩ := q.desc X (c.extend g b) (c.extend_left g b)
    (c.extend_right g b) (c.extend_balance g b)
  refine ⟨f,fun x => (e _ x).trans (c.expand_one g b x),fun d hd => w d ?_⟩
  intro v x
  induction v using c.induction with
  | add a z ha hz =>
    erw [map_add,AddMonoidHom.add_apply,map_add,ha,hz,map_add,AddMonoidHom.add_apply]
  | pure a z =>
    have t : q.pair (c.l a * c.r z) x = c.l a • q.pair (1 : B) (c.l z • x) := by
      rw [← q.balance]
      have eq : (c.l a * c.r z : B) = (c.l a • (c.r z • (1 : B))) := by
        rw [smul_eq_mul,smul_eq_mul,mul_one]
      erw [eq,q.left]
    erw [t,map_smul,hd,extend_prod]

theorem Product.free_op (q : c.Product M (regular B) N) :
    FreeOver (fun a : Rᵐᵒᵖ => c.l a.unop) (q.pair.flip (1 : B)) :=
  q.flip.free

end Frame
end CatLib.Bimonad.Balanced
