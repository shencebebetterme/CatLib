/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:12:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionSimple

/-! # Local spectral data of a reflection

For a shifted product cI + ab, passing to cI + ba loses only the
eigenvalue c and changes the centralizer dimension by a square.
Compare both central vertices via this common outer space.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section

variable {V W V' : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V'] [Module ℂ V']
    (c : ℂ) (a : W →ₗ[ℂ] V) (b : V →ₗ[ℂ] W)

def arm : End ℂ V := c • 1 + a.comp b

theorem arm_apply (x) : arm c a b x = c • x + a (b x) := rfl

theorem swap_cyclotomic (hc : IsOfFinOrder c) (h : cyclotomic (arm c a b)) :
    cyclotomic (arm c b a) := by
  intro z w nw e
  rw [arm_apply] at e
  by_cases p : a w = 0
  · rw [p,map_zero,add_zero] at e
    rwa [← smul_left_injective ℂ nw e]
  exact h z (a w) p (by rw [arm_apply,← map_smul,← map_add,e,map_smul])

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W]

theorem cent_arm (inj : Function.Injective a) (onto : Function.Surjective b) :
    cent (arm c a b) = cent (arm c b a) + (finrank ℂ V - finrank ℂ W)^2 := by
  rw [← cent_translate (arm c a b) c,← cent_translate (arm c b a) c,arm,arm,
    add_sub_cancel_left,add_sub_cancel_left]
  exact cent_swap a b inj onto

theorem transfer (c' : ℂ) (a' : W →ₗ[ℂ] V') (b' : V' →ₗ[ℂ] W)
    (inj : Function.Injective a) (onto : Function.Surjective b)
    (inj' : Function.Injective a') (onto' : Function.Surjective b')
    (hc : IsOfFinOrder c) (hc' : IsOfFinOrder c') {z : ℂ} (hz : IsOfFinOrder z)
    (eq : arm c' b' a' = z • arm c b a) (h : cyclotomic (arm c a b)) :
    cyclotomic (arm c' a' b') ∧
    cent (arm c' a' b') + (finrank ℂ V - finrank ℂ W)^2 =
    cent (arm c a b) + (finrank ℂ V' - finrank ℂ W)^2 := by
  constructor
  · apply swap_cyclotomic _ _ _ hc'
    rw [eq]
    exact (swap_cyclotomic _ _ _ hc h).scale hz
  rw [cent_arm _ _ _ inj onto,cent_arm _ _ _ inj' onto',eq,cent_scale _ (root_ne hz)]
  omega

end

namespace Frame
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Fin 3 → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {q : ℂ} (F : Frame V W q)

def X : End ℂ V := arm 1 (F.u 0) (F.v 0)

def T : End ℂ V := arm q (-F.u 2) (F.v 2)

theorem X_apply (x) : F.X x = x + F.u 0 (F.v 0 x) := by rw [X,arm_apply,one_smul]

theorem T_apply (x) : F.T x = q • x - F.u 2 (F.v 2 x) := by
  rw [T,arm_apply,LinearMap.neg_apply,sub_eq_add_neg]

theorem T_split (x) : F.T x = F.X x + F.u 1 (F.v 1 x) := by
  have e := F.balance x
  rw [Fin.sum_univ_three,sub_smul,one_smul] at e
  rw [T_apply,X_apply,show q • x = _ from (eq_sub_iff_add_eq.mp e).symm]
  abel

variable (hq : IsOfFinOrder q)

theorem diag (nq : q ≠ 0) (i) (w : W i) :
    w + (F.reflect nq).v i ((F.reflect nq).u i w) = q⁻¹ • (w + F.v i (F.u i w)) := by
  rw [entries,Pi.single_eq_same,sub_smul,one_smul,smul_sub,smul_sub,inv_smul_smul₀ nq,smul_add]
  abel

variable [FiniteDimensional ℂ V] [∀ i, FiniteDimensional ℂ (W i)]

include hq in
theorem change_X (h : F.Full) (k : (F.reflect (root_ne hq)).Full) (a : cyclotomic F.X) :
    cyclotomic (F.reflect (root_ne hq)).X ∧
    cent (F.reflect (root_ne hq)).X + (finrank ℂ V - finrank ℂ (W 0))^2 =
      cent F.X + (finrank ℂ F.K - finrank ℂ (W 0))^2 := by
  apply transfer _ _ _ _ _ _ (h.inj 0) (h.onto 0) (k.inj 0) (k.onto 0)
    IsOfFinOrder.one IsOfFinOrder.one (root_inv hq) _ a
  ext w
  simpa only [LinearMap.smul_apply,arm_apply,one_smul] using F.diag (root_ne hq) 0 w

include hq in
theorem change_T (h : F.Full) (k : (F.reflect (root_ne hq)).Full) (a : cyclotomic F.T) :
    cyclotomic (F.reflect (root_ne hq)).T ∧
    cent (F.reflect (root_ne hq)).T + (finrank ℂ V - finrank ℂ (W 2))^2 =
      cent F.T + (finrank ℂ F.K - finrank ℂ (W 2))^2 := by
  apply transfer q (-F.u 2) (F.v 2) q⁻¹ (-(F.reflect (root_ne hq)).u 2) _
    (fun _ _ e => h.inj 2 (neg_injective e)) (h.onto 2)
    (fun _ _ e => k.inj 2 (neg_injective e)) (k.onto 2) hq (root_inv hq) (root_inv hq) _ a
  ext w
  rw [LinearMap.smul_apply,arm_apply,arm_apply,LinearMap.neg_apply,LinearMap.neg_apply,
    map_neg,map_neg,entries,Pi.single_eq_same,smul_add,inv_smul_smul₀ (root_ne hq)]
  rw [sub_smul,one_smul,smul_sub,smul_sub,inv_smul_smul₀ (root_ne hq),smul_neg]
  abel

end Frame

end CatLib.Frobenius.Reflection
