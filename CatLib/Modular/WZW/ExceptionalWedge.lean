/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:08:41 +08:00
-/
module

public import CatLib.Modular.WZW.ExceptionalPair
public import CatLib.Modular.WZW.VectorWedge
import Mathlib.Tactic.FinCases

/-! # Fundamental highest vectors on the exceptional chains

The two minuscule ends in E₆ supply all nodes on the horizontal
chain. Together with the adjoint vector this gives all E₆ labels.
In E₇ the same method applies from the minuscule end to the
trivalent node, and the minuscule pair supplies the adjoint node.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
variable {k : ℕ}

namespace DynkinType

private def leftArm : Equiv.Perm (Fin 6) := (Equiv.swap 1 2).trans (Equiv.swap 1 3)

/-- All six fundamental weights are realized at a common WZW parameter. -/
theorem realizable_fundamental_E₆ (hk : 1 ≤ k) (i : Fin 6) :
    Realizable (E₆.quantumDatum k) (Pi.single i 1) := by
  fin_cases i
  · exact E₆.realizable_chain_permuted leftArm 0 hk (by decide) (by decide) (by decide) (by decide)
  · exact realizable_adjoint_E₆ hk
  · exact E₆.realizable_chain_permuted leftArm 1 hk (by decide) (by decide) (by decide) (by decide)
  · exact E₆.realizable_chain_permuted leftArm 2 hk (by decide) (by decide) (by decide) (by decide)
  · exact E₆.realizable_chain_permuted Fin.revPerm 1 hk (by decide) (by decide) (by decide) (by decide)
  · exact E₆.realizable_chain_permuted Fin.revPerm 0 hk (by decide) (by decide) (by decide) (by decide)

/-- The E₇ minuscule chain and the adjoint node. -/
theorem realizable_E₇_chain_or_adjoint (hk : 1 ≤ k) (i : Fin 7) (hi : i ≠ 1) (hj : i ≠ 2) :
    Realizable (E₇.quantumDatum k) (Pi.single i 1) := by
  fin_cases i
  · exact realizable_adjoint_E₇ hk
  · exact (hi rfl).elim
  · exact (hj rfl).elim
  · exact E₇.realizable_chain_permuted Fin.revPerm 3 hk (by decide) (by decide) (by decide) (by decide)
  · exact E₇.realizable_chain_permuted Fin.revPerm 2 hk (by decide) (by decide) (by decide) (by decide)
  · exact E₇.realizable_chain_permuted Fin.revPerm 1 hk (by decide) (by decide) (by decide) (by decide)
  · exact E₇.realizable_chain_permuted Fin.revPerm 0 hk (by decide) (by decide) (by decide) (by decide)

end DynkinType

namespace Weight

theorem realizable_E₆ (a : Weight .E₆ k) : Realizable (DynkinType.E₆.quantumDatum k) a.val :=
  a.realizable_of_fundamental fun i hi =>
    DynkinType.realizable_fundamental_E₆ ((DynkinType.E₆.comark_pos i).trans_le (a.comark_le i hi)) i

theorem highestVector_ne_zero_E₆ (a : Weight .E₆ k) : a.highestVector ≠ 0 :=
  a.realizable_E₆.highestVector_ne_zero

theorem exists_simple_E₆ (a : Weight .E₆ k) :
    ∃ X : DynkinType.E₆.WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.realizable_E₆.simple

/-- E₇ labels supported on the minuscule chain and the adjoint node. -/
theorem realizable_E₇_of_support (a : Weight .E₇ k) (h₁ : a.val 1 = 0) (h₂ : a.val 2 = 0) :
    Realizable (DynkinType.E₇.quantumDatum k) a.val := by
  apply a.realizable_of_fundamental
  intro i hi
  exact DynkinType.realizable_E₇_chain_or_adjoint
    ((DynkinType.E₇.comark_pos i).trans_le (a.comark_le i hi)) i
    (by rintro rfl; exact hi h₁) (by rintro rfl; exact hi h₂)

end Weight
end CatLib.WZW
