/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:37:18 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Basic
public import CatLib.LinearAlgebra.GramColumns

/-! # The mixed Gram matrix for two different profiles -/

@[expose] public section
namespace CatLib.MoritaClassification.Actions.Model
open Matrix

/-- The source algebra's carrier acts on the simples of the target module. -/
def crossGram (r s : Model) : Matrix (Fin s.rank) (Fin s.rank) ℤ := Matrix.of fun i j =>
  ((List.finRange 24).map fun v => if r.profile v = 0 then (0 : ℤ)
    else (r.profile v : ℤ) * (s.triple.paths (word v) i j : ℤ)).sum

theorem crossGram_apply (r s : Model) (i j : Fin s.rank) :
    r.crossGram s i j = ∑ v : Fin 24, (r.profile v : ℤ) * (s.triple.product (word v) i j : ℤ) := by
  simp only [crossGram, Matrix.of_apply, Fin.sum_univ_def, Triple.product_apply]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases h : r.profile v = 0 <;> simp [h]

@[simp] theorem crossGram_self (r : Model) : r.crossGram r = r.leftGram := rfl

end CatLib.MoritaClassification.Actions.Model
