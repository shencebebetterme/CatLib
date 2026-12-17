/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:37:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.E8Vector
public import CatLib.HopfAlgebra.Quantum.ShortGraphSpecialization
public import CatLib.Modular.WZW.Realizable

/-! # The E₈ adjoint representation at WZW parameters

The 248 weight vectors carry a specialized module with highest
weight the final fundamental weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.E8Adjoint
open QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector
set_option backward.isDefEq.respectTransparency false

variable (k : ℕ)
local notation "D" => DynkinType.E₈.quantumDatum k

/-- The specialized adjoint representation. -/
def adjoint : DynkinType.E₈.WeightModules k := graph.graded D valid

set_option maxRecDepth 4096 in
theorem bound : ∀ b j, -2 ≤ (adjoint k).p.degree b j ∧ (adjoint k).p.degree b j ≤ 2 := by
  change ∀ (b : Fin 248) (j : Fin 8), -2 ≤ label b j ∧ label b j ≤ 2
  decide +kernel

theorem highest : GradedHighest (Pi.single 7 1) (adjoint k) (graph.basis D valid 0) := by
  apply graph.highest
  · funext j
    change label 0 j = ((Pi.single (7 : Fin 8) 1 : Fin 8 → ℕ) j : ℤ)
    revert j
    decide
  · change ∀ i : Fin 8, arrow .pos i 0 = none
    decide
  · change ∀ i : Fin 8, (Pi.single 7 1 : Fin 8 → ℕ) i = 0 → arrow .neg i 0 = none
    decide
  · change ∀ i : Fin 8, (Pi.single 7 1 : Fin 8 → ℕ) i ≤ 1 → graph.second .neg i 0 = none
    decide

theorem realizable_seven : Realizable D (Pi.single 7 1) := ⟨_, _, highest k⟩

theorem realizable_six : Realizable D (Pi.single 6 1) := by
  refine ⟨_, _, (highest k).endNode (bound k) _ ?_⟩
  funext j
  change fundamentalDegree (7 : Fin 8) j +
    (fundamentalDegree (7 : Fin 8) j + (1 : ℤ) * -CartanMatrix.E 8 7 j) =
      ((Pi.single (6 : Fin 8) 1 : Fin 8 → ℕ) j : ℤ)
  revert j
  decide

end CatLib.WZW.E8Adjoint
