/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:33:00 +08:00
-/
import CatLib.FusionCategory.Frobenius.ColoredConfiguration
import CatLib.FusionCategory.Frobenius.ConfigurationTwists
import Lean.Util.CollectAxioms

/-! Checks for the configuration-space comparison in §4. -/

open CatLib CatLib.PlaneConfiguration CatLib.Frobenius.ColoredBraid

variable {I : Type 1} {n : ℕ} (w : Fin n → I)

example : IsEilenbergMacLaneOne (stabilizer w) (Configuration w) :=
  configuration_classifies w

noncomputable example : FundamentalGroup (Configuration w) (basePoint w) ≃* stabilizer w :=
  monodromyBraids w

example (a : (configurationGroup w)ᵐᵒᵖ) :
    artinLoops n (configurationBraids w a).val = Intermediate.forgetLoop (colorPerm w) a :=
  forget_configuration w a

open CatLib.Frobenius

example {a : Ordered n} {c : ℂ} {A : Set (Fin n)} (ha : Separated a A c)
    (hA : A.ncard = 1) : Motion.braid (turn ha) = 1 := by
  obtain ⟨_,g,hg⟩ := Motion.turn_block ha (d := 0) hA
  simpa [blockHalf,Garside.halfTwist_zero] using hg

example {k d : ℕ} (h : k + d < n) :
    loop (projectPath (turn (block_separated n k d))) = artinLoops n (blockHalf n k d ^ 2) :=
  block_turn h

example (g : stabilizer w) :
    g ∈ Sphere.twists (stabilizer w) ↔ Motion.Round g.val :=
  Motion.disk_iff_round g.val

open Lean in
run_cmd do
  for name in [``configuration_classifies, ``monodromyBraids, ``forget_configuration,
      ``Intermediate.covering_mark, ``Intermediate.covering_erase, ``block_turn,
      ``Motion.turn_block, ``Disk.Intervals.twist_eq_square, ``Motion.disk_iff_round,
      ``External.uniform_twist_period] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
