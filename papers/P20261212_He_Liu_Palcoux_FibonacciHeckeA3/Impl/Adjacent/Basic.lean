/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Incidence

/-! # A Gram test for comparing two lifts of a Hecke action

The algebra from the first lift acts in the second lift. By free–forgetful
adjunction the Gram matrix of the free objects is the action of the carrier.
We use sparse path counts to evaluate it.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions.Model

open Matrix

/-- The action of the object prescribed by the minimum internal end. -/
def leftGram (r : Model) : Matrix (Fin r.rank) (Fin r.rank) ℤ := Matrix.of fun i j =>
  ((List.finRange 24).map fun v => if r.profile v = 0 then (0 : ℤ)
    else (r.profile v : ℤ) * (r.triple.paths (word v) i j : ℤ)).sum

theorem leftGram_apply (r : Model) (i j : Fin r.rank) :
    r.leftGram i j = ∑ v : Fin 24, (r.profile v : ℤ) * (r.triple.product (word v) i j : ℤ) := by
  simp only [leftGram, Matrix.of_apply, Fin.sum_univ_def, Triple.product_apply]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases h : r.profile v = 0 <;> simp [h]

end CatLib.MoritaClassification.Actions.Model
