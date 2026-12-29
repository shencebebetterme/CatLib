/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:59:33 +08:00
-/
module

public import CatLib.Models.IzumiXu.Symbols
public import CatLib.FusionCategory.FusionMultiplicity.SparseSymbols

/-! # Pentagons containing the unit

The invertible orbit has representative 0 and the noninvertible orbit
has representative 3. Check the fifteen choices of representatives
containing a unit on the actual multiplicity spaces.
-/

@[expose] public section
namespace CatLib.IzumiXu.Translation
open FusionMultiplicity.IntegerSymbols Coeff

def standard (x : Fin 2) : Label := if x = 0 then 0 else 3

abbrev withUnit (s : Branch) [Add R] : Prop :=
  ∀ a b c d, a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 →
    (symbols s).PentagonAt (standard a) (standard b) (standard c) (standard d)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem mixed (s : Branch) : withUnit s := by
  suffices h : @withUnit s sparseAdd by
    rw [sparseAdd_eq] at h
    exact h
  unfold withUnit PentagonAt
  cases s
  · decide +kernel
  · intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      as_aux_lemma => decide +kernel

end CatLib.IzumiXu.Translation
