/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:15:30 +08:00
-/
module

public import CatLib.Modular.WZW.ExceptionalContraction
public import CatLib.Modular.WZW.ExceptionalSquare
public import CatLib.Modular.WZW.ExceptionalWedge

/-! # Simple highest modules for all E₆ and E₇ labels

The adjoint and its second exterior tensor, the contraction along A₆,
and the wedges from the minuscule end together cover all E₇ nodes.
The E₆ construction is imported from `ExceptionalWedge`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup.Lusztig
variable {k : ℕ}

/-- All seven fundamental weights occur at every positive specialization. -/
theorem DynkinType.realizable_fundamental_E₇ (hk : 1 ≤ k) (i : Fin 7) :
    Realizable (E₇.quantumDatum k) (Pi.single i 1) := by
  by_cases h₁ : i = 1
  · subst i
    exact realizable_E₇_one hk
  by_cases h₂ : i = 2
  · subst i
    exact realizable_E₇_two hk
  exact realizable_E₇_chain_or_adjoint hk i h₁ h₂

namespace Weight
variable (a : Weight .E₇ k)

theorem realizable_E₇ : Realizable (DynkinType.E₇.quantumDatum k) a.val :=
  a.realizable_of_fundamental fun i hi =>
    DynkinType.realizable_fundamental_E₇ ((DynkinType.E₇.comark_pos i).trans_le (a.comark_le i hi)) i

theorem highestVector_ne_zero_E₇ : a.highestVector ≠ 0 :=
  a.realizable_E₇.highestVector_ne_zero

theorem exists_simple_E₇ :
    ∃ X : DynkinType.E₇.WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.realizable_E₇.simple

end Weight
end CatLib.WZW
