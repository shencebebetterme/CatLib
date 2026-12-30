/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:59:58 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Paired
public import CatLib.Classification.RankFour.IzumiXu.Double.Unpaired

/-! # Canonical positions at multiplicity six -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The diagonal and pairing choices cover every reduced solution. -/
theorem canonical {R : Data} {ε : ℂ} (h : Form R ε) : Selected R ε := by
  obtain ⟨U,p,a⟩ := diagonal_action h
  apply Selected.before U
  rw [← zeta_rebase R U] at a
  cases p
  · exact unpaired_select (h.reduced U) a
  · exact paired_select (h.reduced U) a

end CatLib.IzumiXu.Classification.Double
