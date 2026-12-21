/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:07:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Free

/-! # The bimodule of right-linear maps -/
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
variable (c : Frame k R B) (M X : ModuleCat.{u} B)

def homs : AddSubgroup (M →+ X) where
  carrier := {u | ∀ a x, u (c.r a • x) = c.r a • u x}
  zero_mem' := by intro a x; exact (smul_zero _).symm
  add_mem' {f g} u v := by
    intro a x
    rw [AddMonoidHom.add_apply,AddMonoidHom.add_apply,u a x,v a x,smul_add]
  neg_mem' {f} u := by
    intro a x
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,u a x,smul_neg]

variable {M X}

def act (b : B) (f : c.homs M X) : c.homs M X :=
  ⟨c.extend f.val f.property b,fun a => c.extend_right f.val f.property a b⟩

theorem act_add (b d : B) (f : c.homs M X) :
    c.act (b+d) f = c.act b f + c.act d f := by
  apply Subtype.ext
  exact (c.extend f.val f.property).map_add b d

theorem act_left (a : R) (b : B) (f : c.homs M X) (x : M) :
    (c.act (c.l a * b) f).val x = c.l a • (c.act b f).val x :=
  c.extend_left f.val f.property a b x

theorem act_right (a : R) (b : B) (f : c.homs M X) (x : M) :
    (c.act (c.r a * b) f).val x = (c.act b f).val (c.l a • x) :=
  c.extend_balance f.val f.property a b x

theorem act_one (f : c.homs M X) : c.act 1 f = f := by
  apply Subtype.ext
  exact AddMonoidHom.ext (c.expand_one f.val f.property)

theorem act_prod (a b : R) (f : c.homs M X) (x : M) :
    (c.act (c.l a * c.r b) f).val x = c.l a • f.val (c.l b • x) :=
  c.extend_prod f.val f.property a b x

theorem act_mul (b d : B) (f : c.homs M X) :
    c.act (b*d) f = c.act b (c.act d f) := by
  induction b using c.induction with
  | add a b ha hb => rw [add_mul,act_add,act_add,ha,hb]
  | pure a b =>
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    rw [mul_assoc,act_left,act_right,act_prod]

theorem act_sum (b : B) (f g : c.homs M X) :
    c.act b (f+g) = c.act b f + c.act b g := by
  induction b using c.induction with
  | add a b ha hb => rw [act_add,ha,hb,act_add,act_add,add_add_add_comm]
  | pure a b =>
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change _ = (c.act _ f).val x + (c.act _ g).val x
    rw [act_prod,act_prod,act_prod]
    exact smul_add _ _ _

instance homs_module : Module B (c.homs M X) where
  smul := c.act
  one_smul := c.act_one
  mul_smul := c.act_mul
  add_smul := c.act_add
  smul_add := c.act_sum
  zero_smul f := Subtype.ext (c.extend f.val f.property).map_zero
  smul_zero b := by
    have h := c.act_sum b (0 : c.homs M X) 0
    rw [add_zero] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm

def internal (M X : ModuleCat.{u} B) : ModuleCat.{u} B := ModuleCat.of B (c.homs M X)

end Frame
end CatLib.Bimonad.Balanced
