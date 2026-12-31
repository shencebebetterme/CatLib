/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:56:03 +08:00
-/
module

public import Mathlib.Topology.Ultrafilter
public import Mathlib.Topology.ClusterPt

/-! # Testing a local implication by limits along ultrafilters -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Filter Topology

theorem local_test {X : Type} [TopologicalSpace X] {x : X} {P Q : X → Prop}
    (h : ∀ (I : Type) (u : Ultrafilter I) (a : I → X), Tendsto a (u : Filter I) (𝓝 x) →
      (∀ i, P (a i)) → ∀ᶠ i in (u : Filter I), Q (a i)) :
    ∀ᶠ z in 𝓝 x, P z → Q z := by
  by_contra bad
  let s := {z | P z ∧ ¬ Q z}
  have c : x ∈ closure s := by
    rw [mem_closure_iff_frequently]
    intro e
    exact bad (e.mono fun z hz hp => of_not_not fun hq => hz ⟨hp,hq⟩)
  have m : MapClusterPt x ⊤ (Subtype.val : s → X) := by
    rw [MapClusterPt,map_top,Subtype.range_coe,← mem_closure_iff_clusterPt]
    exact c
  obtain ⟨u,_,l⟩ := mapClusterPt_iff_ultrafilter.mp m
  obtain ⟨i,hi⟩ := (h s u Subtype.val l fun i => i.property.1).exists
  exact i.property.2 hi

end CatLib.Frobenius.External.Companion.Evaluation
