/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:59:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralPrimitives

/-! # Reading an interval from two normalized primitives -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Module Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Coordinates
open Sphere Hodge.Weighted groupCohomology
open Spectrum (circle)
variable {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {P : Set ℂ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {α : FreePair → FreePair} {σ : Representation ℂ (Ordered r 4) V}

variable [FiniteDimensional ℂ V] {μ : Weights (Ordered r 4)}
    {b : cocycles₁ (Rep.of σ)} {v w z : V}

theorem solve (hr : 0 < r) (h : System μ V) (s : σ.IsSemisimpleRepresentation)
    (m : z ∈ support b) : lift μ (diff σ z) = z := by
  have a : lift μ (diff σ z) ∈ support b := by
    have le : Submodule.span ℂ (range (diff σ z)) ≤ (support b).toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g,rfl⟩
      exact (support b).toSubmodule.sub_mem ((support b).apply_mem_toSubmodule _ m) m
    exact le (lift_mem_span μ _)
  apply sub_eq_zero.mp
  refine fixed_zero hr s ((support b).toSubmodule.sub_mem a m) ?_
  intro g
  have t := congrFun (h.norm σ s z).solve g
  rw [diff,diff] at t
  rw [map_sub,eq_add_of_sub_eq t]
  abel

theorem from_shifts (hr : 0 < r) (h : System μ V) (s : σ.IsSemisimpleRepresentation)
    (l : lift μ (shift b v).val = 0)
    (m : lift μ (fun x => shift b w (Four.turnPair r x)) = 0)
    (gap : v-w ∈ support (shift b v)) :
    (h.forms.form σ s).value b = v - w := by
  have a : lift μ b.val = lift μ (diff σ v) := by
    rw [← sub_eq_zero,← map_sub]
    exact l
  have t : lift μ (fun x => b (Four.turnPair r x)) = lift μ (diff σ w) := by
    rw [← (h.norm σ s w).agree,← sub_eq_zero,← map_sub]
    exact m
  have e : diff σ v - diff σ w = diff σ (v-w) := by
    funext x
    rw [Pi.sub_apply,diff,diff,diff,map_sub]
    abel
  rw [Hodge.Weighted.period,a,t,← map_sub,e]
  exact solve hr h s gap

end Coordinates

end CatLib.Frobenius.Growth
