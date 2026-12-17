/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:00:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidEntry
public import CatLib.FusionCategory.Frobenius.VacuumCharacter

/-! # Bounded braiding entries and vacuum basis changes

The structural maps have bounded lattice size. Closing them against
moving columns and rows gives bounds even when the gauge matrices
themselves have no uniform bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P : N.RigidForm k)

open FusionTree TreeFrame
attribute [local instance] RigidForm.fusion

attribute [local instance] line_simple
open Semisimple Filter
variable {d : FusionTree I × FusionTree I → ℕ} {w : AbsoluteValue k ℝ≥0}
    (l : ℕ → Lattice k P.line d) (b : ℕ → Bases N k)
    (hb : ∀ n, Normalized (b n))
    (hr : StageBounds (fun n => (l n).sizes w))
    (hv : VertexBounds (fun n => (l n).sizes w) (fun n => vertices P (b n)))

include hb hr hv in
theorem braid_bound (B : BraidedCategory P.Space)
    (hB : ∀ a t, Bounded (fun n => (l n).sizes w) (node (leaf a) (leaf t))
      (node (leaf t) (leaf a)) (fun _ => (B.braiding (P.line a) (P.line t)).hom))
    (z : Index I M) :
    ∃ D, ∀ᶠ n in atTop, w ((data N).act (gauge (b n)) (braid P.data B) z) ≤ D := by
  obtain ⟨a,t,c,i,j⟩ := z
  by_cases hi : N.allows a t c i
  · by_cases hj : N.allows t a c j
    · obtain ⟨D,hD⟩ := coefficient_bound l hr (hv a t c ⟨i,hi⟩).1
        (hB a t) (hv t a c ⟨j,hj⟩).2
      refine ⟨D,hD.mono fun n hn => ?_⟩
      rw [← braid_coeff P B (b n) (hb n) a t c ⟨i,hi⟩ ⟨j,hj⟩]
      exact hn
    · refine ⟨0,Eventually.of_forall fun n => ?_⟩
      rw [braid,← entries_change,entries,LineScales.unsupported t a c j hj,map_zero]
  · refine ⟨0,Eventually.of_forall fun n => ?_⟩
    rw [braid,← entries_change]
    simp [entries,gen,Rules.pure,hi]

def vacuumSlot (a : I) : Active N a (P.dual a) N.unit :=
  ⟨N.unitSlot,by simp [Vacuum.allowed P a]⟩

def VacuumBounds (r : ℕ → Sizes P.line) := ∀ a,
    Bounded r (leaf N.unit) (node (leaf a) (leaf (P.dual a)))
      (fun _ => (reference P a (P.dual a)).col N.unit (vacuumSlot P a)) ∧
    Bounded r (node (leaf a) (leaf (P.dual a))) (leaf N.unit)
      (fun _ => (reference P a (P.dual a)).row N.unit (vacuumSlot P a))

include hb hr hv in
theorem vacuum_bound (hz : VacuumBounds P (fun n => (l n).sizes w)) (a : I) :
    (∃ D, ∀ᶠ n in atTop, w (Vacuum.entry P a (gauge (b n))) ≤ D) ∧
      ∃ D, ∀ᶠ n in atTop, w (Vacuum.entry P a (gauge (b n))⁻¹) ≤ D := by
  let i := vacuumSlot P a
  obtain ⟨hc,hp⟩ := hv a (P.dual a) N.unit i
  obtain ⟨hc₀,hp₀⟩ := hz a
  constructor
  · obtain ⟨D,hD⟩ := simple_bound l hr (hc.comp hp₀ hr)
    refine ⟨D,hD.mono fun n hn => ?_⟩
    rw [vertex_forward P (b n) (hb n)] at hn
    exact hn
  · obtain ⟨D,hD⟩ := simple_bound l hr (hc₀.comp hp hr)
    refine ⟨D,hD.mono fun n hn => ?_⟩
    rw [vertex_backward P (b n) (hb n)] at hn
    exact hn

end CatLib.Frobenius.BraidCoordinates
