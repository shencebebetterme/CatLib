/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:31:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.F4Vector
public import CatLib.HopfAlgebra.Quantum.ShortGraphSpecialization
public import CatLib.Modular.WZW.Realizable

/-! # The short fundamental weights of F₄

Specialize the integral 26-dimensional module at the WZW parameter.
Its highest vector and its exterior tensor give the two short nodes.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open QuantumGroup QuantumGroup.Lusztig QuantumGroup.F4Vector
set_option backward.isDefEq.respectTransparency false

namespace F4Short
variable (k : ℕ)
local notation "D" => DynkinType.F₄.quantumDatum k

/-- The specialized short-root representation. -/
def module26 : DynkinType.F₄.WeightModules k := graph.graded D valid

theorem bound : ∀ b j, -2 ≤ (module26 k).p.degree b j ∧ (module26 k).p.degree b j ≤ 2 := by
  change ∀ (b : Fin 26) (j : Fin 4), -2 ≤ label b j ∧ label b j ≤ 2
  decide

theorem highest : GradedHighest (Pi.single 3 1) (module26 k) (graph.basis D valid 0) := by
  apply graph.highest
  · funext j
    change label 0 j = ((Pi.single (3 : Fin 4) 1 : Fin 4 → ℕ) j : ℤ)
    revert j
    decide
  · change ∀ i : Fin 4, arrow .pos i 0 = none
    decide
  · change ∀ i : Fin 4, (Pi.single 3 1 : Fin 4 → ℕ) i = 0 → arrow .neg i 0 = none
    decide
  · change ∀ i : Fin 4, (Pi.single 3 1 : Fin 4 → ℕ) i ≤ 1 → graph.second .neg i 0 = none
    decide

theorem realizable_three : Realizable D (Pi.single 3 1) := ⟨_, _, highest k⟩

theorem realizable_two : Realizable D (Pi.single 2 1) := by
  refine ⟨_, _, (highest k).endNode (bound k) _ ?_⟩
  funext j
  change fundamentalDegree (3 : Fin 4) j +
    (fundamentalDegree (3 : Fin 4) j + (1 : ℤ) * -CartanMatrix.F₄ 3 j) =
      ((Pi.single (2 : Fin 4) 1 : Fin 4 → ℕ) j : ℤ)
  revert j
  decide

end F4Short
end CatLib.WZW
