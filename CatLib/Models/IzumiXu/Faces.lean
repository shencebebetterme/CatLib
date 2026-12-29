/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:56:06 +08:00
-/
module

public import CatLib.Models.IzumiXu.Translation

/-! # The associator under a change of trivalent bases

A single vertex can be translated at a time. These four identities suffice
for composing translations without a simultaneous five-vertex gauge table.
-/

@[expose] public section
namespace CatLib.IzumiXu.Translation
open FusionMultiplicity.IntegerSymbols
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

variable (s : Branch)

theorem first : ∀ p, (action s).Face (rotate s) p 0 0 0 := by
  cases s <;> unfold Relabeling.Face <;> as_aux_lemma => decide +kernel

theorem second : ∀ p, (action s).Face (rotate s) 0 p 0 0 := by
  cases s <;> unfold Relabeling.Face <;> as_aux_lemma => decide +kernel

theorem third : ∀ p, (action s).Face (rotate s) 0 0 p 0 := by
  cases s <;> unfold Relabeling.Face <;> as_aux_lemma => decide +kernel

theorem last : ∀ p, (action s).Face (rotate s) 0 0 0 p := by
  cases s <;> unfold Relabeling.Face <;> as_aux_lemma => decide +kernel

theorem identity : (action s).Face (rotate s) 0 0 0 0 := first s 0

end CatLib.IzumiXu.Translation
