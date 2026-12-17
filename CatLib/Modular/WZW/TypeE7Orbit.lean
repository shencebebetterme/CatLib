/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:25:21 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Letter
public import CatLib.Modular.WZW.OrbitTable

/-! # The 56 weights in the minuscule E₇ orbit -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType QuantumGroup.Lusztig WeightModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "J" => Bool × Fin 28

theorem reflect_step : ∀ (i : Fin 7) (j : J),
    ∃ u : J, reflectedDegree (E₇.quantumDatum 0) i (step j) = step u := by
  change ∀ (i : Fin 7) (j : J), ∃ u : J, step j - step j i • E₇.cartan i = step u
  decide +kernel

theorem vector_table : OrbitTable (vector hk) step := by
  refine ⟨step_injective,⟨(true,0),vector_degree hk⟩,?_,reflect_step⟩
  rw [vector_degree]
  change ∀ j : J, (∀ i : Fin 7, 0 ≤ step j i) → step (true,0) = step j
  decide +kernel

theorem vector_orbit (x : (vector hk).Orbit) :
    ∃ j : J, E₇.dynkinCoordinates x.val = step j := (vector_table hk).orbit x

theorem vector_mem (j : J) :
    E₇.dynkinCoordinates.symm (step j) ∈ Set.range (vector hk).translate :=
  (vector_table hk).mem j

def vectorEquiv : (J) ≃ (vector hk).Orbit := (vector_table hk).equiv

theorem vector_card : Nat.card (vector hk).Orbit = 56 :=
  (Nat.card_congr (vectorEquiv hk)).symm.trans (by simp [Nat.card_eq_fintype_card])

end CatLib.WZW.TypeE7
