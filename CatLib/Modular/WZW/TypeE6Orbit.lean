/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:34:30 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Letter
public import CatLib.Modular.WZW.OrbitTable

/-! # The two 27-element minuscule orbits in E₆ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType QuantumGroup.Lusztig WeightModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
variable {k : ℕ} (hk : 1 ≤ k) (s : Bool)

theorem reflect_step : ∀ (s : Bool) (i : Fin 6) (j : Fin 27),
    ∃ u, reflectedDegree (E₆.quantumDatum 0) i (step (s,j)) = step (s,u) := by
  change ∀ (s : Bool) (i : Fin 6) (j : Fin 27),
    ∃ u, step (s,j) - step (s,j) i • E₆.cartan i = step (s,u)
  decide +kernel

theorem vector_table : OrbitTable (vector hk s) (fun j => step (s,j)) := by
  refine ⟨fun _ _ e => (Prod.mk.inj (step_injective e)).2,⟨topIndex s,vector_degree hk s⟩,
    ?_,reflect_step s⟩
  rw [vector_degree]
  change ∀ j : Fin 27, (∀ i : Fin 6, 0 ≤ step (s,j) i) → step (s,topIndex s) = step (s,j)
  revert s
  decide +kernel

theorem vector_orbit (x : (vector hk s).Orbit) :
    ∃ j, E₆.dynkinCoordinates x.val = step (s,j) := (vector_table hk s).orbit x

theorem vector_mem (j : Fin 27) :
    E₆.dynkinCoordinates.symm (step (s,j)) ∈ Set.range (vector hk s).translate :=
  (vector_table hk s).mem j

def vectorEquiv : Fin 27 ≃ (vector hk s).Orbit := (vector_table hk s).equiv

theorem vector_card : Nat.card (vector hk s).Orbit = 27 :=
  (Nat.card_congr (vectorEquiv hk s)).symm.trans (by simp)

end CatLib.WZW.TypeE6
