/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:20:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformPrimitives

/-! # Scalar equations common to every solution of a section problem -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Coordinates
open Sphere Hodge.Weighted groupCohomology
variable {G : Type} {ι : Type*} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {P Q : Hodge.Weighted.Weights G → Prop} {μ : Hodge.Weighted.Weights G}

/-- The candidate satisfies every scalar linear equation that follows
from a given condition on the four-point section. -/
def Consequences (P : Hodge.Weighted.Weights G → Prop) (μ : Hodge.Weighted.Weights G) : Prop :=
  ∀ f a, (∀ ν, P ν → ν f = a) → μ f = a

theorem common_equations (P : ι → Hodge.Weighted.Weights G → Prop)
    (fin : ∀ s : Finset ι, ∃ ν, ∀ i ∈ s, P i ν) :
    ∃ μ, ∀ i, Consequences (P i) μ := by
  let J := {e : ι × (G → ℂ) × ℂ // ∀ ν, P e.1 ν → ν e.2.1 = e.2.2}
  have h (s : Finset J) : ∃ ν : Hodge.Weighted.Weights G,
      ∀ j ∈ s, ν j.val.2.1 = j.val.2.2 := by
    obtain ⟨ν,m⟩ := fin (s.image fun j => j.val.1)
    exact ⟨ν,fun j u => j.property ν (m _ (Finset.mem_image_of_mem _ u))⟩
  obtain ⟨μ,e⟩ := Hodge.Weighted.simultaneous (fun j : J => j.val.2.1) (fun j => j.val.2.2) h
  exact ⟨μ,fun i f a c => e ⟨(i,f,a),c⟩⟩

theorem Consequences.mono (h : Consequences P μ) (u : ∀ ν, P ν → Q ν) : Consequences Q μ :=
  fun _ _ e => h _ _ (fun ν v => e ν (u ν v))

theorem Consequences.witness (h : Consequences P μ) : ∃ ν, P ν := by
  by_contra! n
  exact zero_ne_one ((map_zero μ).symm.trans (h 0 1 fun ν a => (n ν a).elim))

theorem Consequences.member (h : Consequences P μ) (f : G → V) (a : V) (U : Submodule ℂ V)
    (u : ∀ ν, P ν → lift ν f - a ∈ U) : lift μ f - a ∈ U := by
  by_contra e
  obtain ⟨L,n,k⟩ := Submodule.exists_le_ker_of_notMem e
  have l (ν : Hodge.Weighted.Weights G) :
      lift ν f - a ∈ LinearMap.ker L ↔ ν (fun g => L (f g)) = L a := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero,show lift ν f = value ν f from rfl,pair]
  exact n ((l μ).mpr (h _ _ fun ν m => (l ν).mp (k (u ν m))))

theorem Consequences.exact (h : Consequences P μ) (f : G → V) (a : V)
    (u : ∀ ν, P ν → lift ν f = a) : lift μ f = a := by
  simpa only [Submodule.mem_bot,sub_eq_zero] using
    h.member f a ⊥ (fun ν m => by rw [u ν m,sub_self]; exact Submodule.zero_mem _)

variable {r : ℕ} {w : Hodge.Weighted.Weights (Ordered r 4)}

/-- The endpoint and coboundary conditions are linear equations. -/
theorem Consequences.system (h : Consequences (fun ν => Hodge.Weighted.System ν V) w) :
    Hodge.Weighted.System w V := by
  have solve {σ : Representation ℂ (Ordered r 4) V} {g : Ordered r 4}
      (f : Ordered r 4 → V) (x : V)
      (a : ∀ ν, Hodge.Weighted.System ν V → diff σ (lift ν f) g = x) :
      diff σ (lift w f) g = x := by
    let L := σ g - 1
    change L (lift w f) = x
    rw [lift_map]
    apply h.exact
    intro ν m
    rw [← lift_map]
    exact a ν m
  refine ⟨fun σ s b => solve _ _ (fun _ m => m.start σ s b),fun σ s z => ⟨?_,?_⟩⟩
  · exact funext fun g => solve _ _ (fun _ m => congrFun (m.norm σ s z).solve g)
  rw [← sub_eq_zero,← lift_sub]
  refine h.exact _ _ fun ν m => ?_
  rw [lift_sub,(m.norm σ s z).agree,sub_self]

end Coordinates

end CatLib.Frobenius.Growth
