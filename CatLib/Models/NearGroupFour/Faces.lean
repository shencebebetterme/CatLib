/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:47:05 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Translation
public import CatLib.Models.NearGroupFour.Phase

/-! # Change of basis for a single associator

The four vertices of the quadrilateral yield four transformations.
Each is verified for all trivalent channels, including repeated X labels.
-/

@[expose] public section
namespace CatLib.NearGroupFour.Translation

open Coeff FusionMultiplicity.IntegerSymbols

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

variable (s : Shape)

theorem first : ∀ v, (action s (arithmetic s)).Face (rotate s) v 0 0 0 := by
  cases s <;> unfold Relabeling.Face <;> as_aux_lemma => decide +kernel

theorem second : ∀ v, (action s (arithmetic s)).Face (rotate s) 0 v 0 0 := by
  cases s <;> unfold Relabeling.Face <;> as_aux_lemma => decide +kernel

theorem third : ∀ v, (action s (arithmetic s)).Face (rotate s) 0 0 v 0 := by
  cases s <;> unfold Relabeling.Face <;> as_aux_lemma => decide +kernel

theorem last : ∀ v, (action s (arithmetic s)).Face (rotate s) 0 0 0 v := by
  cases s <;> unfold Relabeling.Face <;> as_aux_lemma => decide +kernel

end CatLib.NearGroupFour.Translation
