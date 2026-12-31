/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:34:14 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PentagonEquations
public import CatLib.FusionCategory.Frobenius.FrameAverage

/-! # Correction of a scalar weight on four-point cocycles

A weight on a collection of edge cocycles can be corrected on all other
cocycles. Subtract the exact part of a reference section before perturbing
it and project the perturbation onto invariants of the first meridian.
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

variable {G : Type} [Group G]

def translate (g : G) : End ℂ (G → ℂ) where
  toFun v h := v (g*h) - v g
  map_add' _ _ := funext fun _ => add_sub_add_comm _ _ _ _
  map_smul' t _ := funext fun _ => (smul_sub t _ _).symm

def exactPart (ν : Hodge.Weighted.Weights G) : End ℂ (G → ℂ) :=
  LinearMap.pi fun g => ν.comp (translate g) - ν

def remainder (μ ν : Hodge.Weighted.Weights G) :=
  (μ - ν).comp (LinearMap.id - exactPart ν)

def adjust (μ ν : Hodge.Weighted.Weights (Ordered r 4)) :=
  ν + (r : ℂ)⁻¹ • ∑ i ∈ Finset.range r,
    (remainder μ ν).comp (translate (Four.zero r ^ i))

omit [Group G] in
theorem pairing (μ : Hodge.Weighted.Weights G) (f : G → V) (l : Dual ℂ V) :
    l (lift μ f) = μ (fun g => l (f g)) := Hodge.Weighted.pair _ _ _

omit [FiniteDimensional ℂ V] in
theorem translated (b : cocycles₁ (Rep.of σ)) (l : Dual ℂ V) (g : Ordered r 4) :
    translate g (fun h => l (b.val h)) = fun h => l (σ g (b.val h)) := by
  funext h
  change l (b.val (g*h)) - l (b.val g) = _
  rw [(mem_cocycles₁_iff _).mp b.2,map_add,add_sub_cancel_right]

theorem exact_part (ν : Hodge.Weighted.Weights (Ordered r 4)) (b : cocycles₁ (Rep.of σ))
    (l : Dual ℂ V) : exactPart ν (fun g => l (b.val g)) =
      fun g => l (diff σ (lift ν b.val) g) := by
  funext g
  change ν (translate g (fun h => l (b.val h))) - ν _ = _
  rw [translated,diff,map_sub,lift_map,pairing,pairing]

theorem residual (μ ν : Hodge.Weighted.Weights (Ordered r 4)) (b : cocycles₁ (Rep.of σ)) :
    lift (remainder μ ν) b.val =
    lift μ b.val - lift ν b.val - (lift μ (diff σ (lift ν b.val)) -
      lift ν (diff σ (lift ν b.val))) := by
  apply Hodge.Weighted.ext
  intro l
  simp only [map_sub,pairing,remainder,LinearMap.comp_apply,LinearMap.sub_apply,
    LinearMap.id_apply,exact_part]

theorem apply (μ ν : Hodge.Weighted.Weights (Ordered r 4)) (b : cocycles₁ (Rep.of σ)) :
    lift (adjust μ ν) b.val = lift ν b.val +
      Four.mean (Rep.of σ) r (Four.zero r) (lift (remainder μ ν) b.val) := by
  apply Hodge.Weighted.ext
  intro l
  rw [Four.mean_apply,map_add,map_smul,map_sum,pairing,pairing]
  simp only [adjust,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,translated]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [lift_map,pairing]

end Correction

end CatLib.Frobenius.Growth.Torus
