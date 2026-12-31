/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:35:00 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.ScalarCorrection
public import CatLib.FusionCategory.Frobenius.UniformPrimitives

/-! # A normalized section extending prescribed endpoint data
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open groupCohomology Sphere Hodge Hodge.Weighted
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (Ordered r 4) V} {ρ : Representation ℂ (Ordered r 5) V}
  {μ ν : Hodge.Weighted.Weights (Ordered r 4)}


namespace Correction

theorem exact (h : Hodge.Weighted.System ν V) (s : σ.IsSemisimpleRepresentation)
    (μ : Hodge.Weighted.Weights (Ordered r 4)) (z : V) :
    lift (adjust μ ν) (diff σ z) = lift ν (diff σ z) := by
  have k : lift (remainder μ ν) (diff σ z) = 0 := by
    have t := residual μ ν (coboundary σ z)
    change lift _ (diff σ z) = lift μ (diff σ z) - lift ν (diff σ z) -
      (lift μ (diff σ (lift ν (diff σ z))) - lift ν (diff σ (lift ν (diff σ z)))) at t
    rwa [(h.norm σ s z).solve,sub_self] at t
  rw [show diff σ z = (coboundary σ z).val from rfl,apply]
  rw [show lift (remainder μ ν) (coboundary σ z).val = 0 from k,map_zero,add_zero]

theorem system (h : Hodge.Weighted.System ν V)
    (μ : Hodge.Weighted.Weights (Ordered r 4)) : Hodge.Weighted.System (adjust μ ν) V := by
  constructor
  · intro σ s b
    rw [apply,← h.start σ s b]
    have fix := (Four.mean_comm (Rep.of σ) r (Commute.refl (Four.zero r))
      (lift (remainder μ ν) b.val)).symm.trans
      (Four.mean_shift _ (Four.pair_period r _) _)
    rw [diff,map_add,fix,add_sub_add_right_eq_sub]
    rfl
  intro σ s z
  have t : Representation.IsSemisimpleRepresentation (σ.comp (Four.turnPair r)) :=
    Four.ss_reverse (fun _ : Unit => σ) () s
  constructor
  · rw [exact h s]
    exact (h.norm σ s z).solve
  change lift (adjust μ ν) (diff (σ.comp (Four.turnPair r)) z) = _
  rw [exact h t,exact h s]
  exact (h.norm σ s z).agree

theorem common (hr : 0 < r) (h : Hodge.Weighted.System ν V)
    (s : σ.IsSemisimpleRepresentation) (z : V)
    (k : diff σ (lift μ (diff σ z)) = diff σ z) :
    lift μ (diff σ z) = lift ν (diff σ z) := by
  apply sub_eq_zero.mp
  let b := coboundary σ z
  refine fixed_zero hr s ((Hodge.Weighted.support b).toSubmodule.sub_mem (lift_mem_span μ (diff σ z))
    (lift_mem_span ν (diff σ z))) ?_
  intro g
  have t := congrFun (k.trans (h.norm σ s z).solve.symm) g
  unfold diff at t
  rw [map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp t

theorem preserve (hr : 0 < r) (h : Hodge.Weighted.System ν V)
    (s : σ.IsSemisimpleRepresentation) (b : cocycles₁ (Rep.of σ))
    (a : diff σ (lift μ b.val) (Four.zero r) = b (Four.zero r))
    (k : ∀ z, diff σ (lift μ (diff σ z)) = diff σ z) :
    lift (adjust μ ν) b.val = lift μ b.val := by
  have e := a.trans (h.start σ s b).symm
  unfold diff at e
  have fix : σ (Four.zero r) (lift μ b.val - lift ν b.val) =
      lift μ b.val - lift ν b.val := by
    rw [map_sub,sub_eq_sub_iff_sub_eq_sub.mp e]
  rw [apply,residual,common hr h s _ (k _),sub_self,sub_zero,
    Four.mean_fixes _ hr fix,add_sub_cancel]

end Correction

end CatLib.Frobenius.Growth.Torus
