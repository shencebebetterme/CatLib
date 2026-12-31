/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:01:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SideCocycles

/-! # Lift a correction without changing the prescribed exact quotients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (Ordered r 4) V} {τ : Representation ℂ (Ordered r 4) W}
    {b : cocycles₁ (Rep.of σ)}

/-- Correct the value upstairs by an element of the shifted span.
Every map carrying the original cocycle to the coboundary of the
original primitive kills the correction. -/
theorem Core.correct (hr : 0 < r) {c : cocycles₁ (Rep.of τ)}
    (L : V →ₗ[ℂ] W) (lin : ∀ g x, L (σ g x) = τ g (L x))
    (eq : ∀ g, L (b g) = c g)
    {w : V} (m : w ∈ support b) (a : diff σ w (Four.zero r) = b (Four.zero r))
    {v : W} (h : Core c v) (z : diff τ v (Four.zero r) = c (Four.zero r)) :
    ∃ w' ∈ support b, L w' = v ∧ diff σ w' (Four.zero r) = b (Four.zero r) ∧
      w' - w ∈ support (shift b w) := by
  have mem : L w ∈ support c := by
    change L w ∈ (support c).toSubmodule
    rw [← map_support L eq]
    exact ⟨w,m,rfl⟩
  have same (g) : L (shift b w g) = shift c (L w) g := by
    rw [shift_apply,map_sub,map_sub,lin,eq,shift_apply]
  have f : τ (Four.zero r) (v - L w) = v - L w := by
    have e := congrArg L a
    rw [diff,map_sub,lin,eq,← z,diff] at e
    rw [map_sub,eq_add_of_sub_eq e]
    abel
  obtain ⟨u,t,e,q⟩ := lift_fixed hr L same lin (h _ mem) f
  refine ⟨w+u,(support b).toSubmodule.add_mem m (shift_le m t),
    by rw [map_add,q,add_sub_cancel],?_,by rwa [add_sub_cancel_left]⟩
  rw [diff,map_add,e,add_sub_add_right_eq_sub]
  exact a

theorem Core.keep {u v : V} (h : v-u ∈ support (shift b u))
    (L : V →ₗ[ℂ] W) (e : ∀ g, L (b g) = L (diff σ u g)) :
    L v = L u := by
  have i : (support (shift b u)).toSubmodule ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change L (b g - diff σ u g) = 0
    rw [map_sub,e,sub_self]
  rw [← sub_eq_zero,← map_sub]
  exact i h

end CatLib.Frobenius.Hodge.Weighted
