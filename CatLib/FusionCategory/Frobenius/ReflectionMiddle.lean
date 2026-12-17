/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:13:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionArm

/-! # The middle factor of the reflected triple

Write T = XY. Solving Xp = u₁w introduces the auxiliary vector
t = v₀p. Its equation is rescaled by the same scalar on both sides,
so t also solves the reflected equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Frame
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Fin 3 → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {q : ℂ} (F : Frame V W q)

variable [FiniteDimensional ℂ V] (a : cyclotomic F.X)

def pick : W 1 →ₗ[ℂ] V :=
  (LinearEquiv.ofBijective F.X
    ⟨a.injective,LinearMap.injective_iff_surjective.mp a.injective⟩).symm.toLinearMap.comp (F.u 1)

theorem X_pick (w) : F.X (F.pick a w) = F.u 1 w :=
  (LinearEquiv.ofBijective F.X
    ⟨a.injective,LinearMap.injective_iff_surjective.mp a.injective⟩).apply_symm_apply _

theorem pick_inj (h : F.Full) : Function.Injective (F.pick a) := by
  intro w z e
  apply h.inj 1
  rw [← F.X_pick a,← F.X_pick a,e]

def Y : End ℂ V := arm 1 (F.pick a) (F.v 1)

theorem XY : F.X * F.Y a = F.T := by
  ext x
  rw [End.mul_apply,Y,arm_apply,one_smul,map_add,X_pick,T_split]

theorem pick_eq (w) (t : W 0) (e : t + F.v 0 (F.u 0 t) = F.v 0 (F.u 1 w)) :
    F.pick a w = F.u 1 w - F.u 0 t := by
  apply a.injective
  rw [X_pick,X_apply,map_sub,← e,add_sub_cancel_right,sub_add_cancel]

include a in
theorem correction (w) :
    ∃ t, t + F.v 0 (F.u 0 t) = F.v 0 (F.u 1 w) := by
  refine ⟨F.v 0 (F.pick a w),?_⟩
  rw [← map_add,← F.X_apply,F.X_pick]

variable [∀ i, FiniteDimensional ℂ (W i)]
  (hq : IsOfFinOrder q) (a' : cyclotomic (F.reflect (root_ne hq)).X)

theorem middle_eq :
    arm 1 ((F.reflect (root_ne hq)).v 1) ((F.reflect (root_ne hq)).pick a') =
    q⁻¹ • arm 1 (F.v 1) (F.pick a) := by
  let G := F.reflect (root_ne hq)
  ext w
  obtain ⟨t,e⟩ := F.correction a w
  have e' : t + G.v 0 (G.u 0 t) = G.v 0 (G.u 1 w) := by
    rw [F.diag,e,F.entries _ 0 1,Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      smul_zero,sub_zero]
  rw [LinearMap.smul_apply,arm_apply,arm_apply,one_smul,F.pick_eq a w t e,
    G.pick_eq a' w t e',map_sub,map_sub,← add_sub_assoc,← add_sub_assoc,
    F.diag,F.entries _ 1 0,Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    smul_zero,sub_zero,smul_sub]

theorem change_Y (h : F.Full) (k : (F.reflect (root_ne hq)).Full) (b : cyclotomic (F.Y a)) :
    cyclotomic ((F.reflect (root_ne hq)).Y a') ∧
    cent ((F.reflect (root_ne hq)).Y a') + (finrank ℂ V - finrank ℂ (W 1))^2 =
      cent (F.Y a) + (finrank ℂ F.K - finrank ℂ (W 1))^2 :=
  transfer _ _ _ _ _ _ (F.pick_inj a h) (h.onto 1) ((F.reflect _).pick_inj a' k) (k.onto 1)
    IsOfFinOrder.one IsOfFinOrder.one (root_inv hq) (F.middle_eq a hq a') b

end Frame

end CatLib.Frobenius.Reflection
