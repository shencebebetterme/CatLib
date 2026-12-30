/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:15:13 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Channels
public import CatLib.FusionCategory.NearGroup.VacuumLoop
public import CatLib.Models.IzumiXu.Galois.Parameters

/-! # The signed vacuum coefficient in an arbitrary rigid realization -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

theorem loop_irrational (δ : ℂ) (h : δ ^ 2 = s.mult * δ + 3) (z : ℚ) : δ ≠ z := by
  obtain ⟨σ,m⟩ := Galois.exists_move s
  intro dz
  have fixed : σ δ = δ := by rw [dz,map_ratCast]
  rcases (Galois.dimensions s δ).mp h with rfl|rfl
  · exact m fixed
  · rw [map_sub,map_natCast] at fixed
    exact m (sub_right_injective fixed)

set_option quotPrecheck false
variable (R : Solution s)
local notation "t₀" => (shape s).cross R 0 0

/-- Nonvanishing and the exact signed equation forced by rigidity. -/
theorem vacuum_loop [RigidCategory R.Space] :
    t₀ ≠ 0 ∧ ∃ ε : ℂ, ε ^ 2 = 1 ∧
      (Fintype.card Group : ℂ) * t₀ ^ 2 + ε * (Fintype.card (Slots s) : ℂ) * t₀ = 1 ∧
      ∀ z : ℚ, ε * t₀ ≠ (z : ℂ) := by
  apply (shape s).vacuum_loop R dual involutive (vacuum_unique s) rfl
  simpa [Slots,Group] using loop_irrational s

end CatLib.IzumiXu.Classification
