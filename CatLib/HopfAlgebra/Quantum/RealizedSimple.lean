/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:44:47 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightHighest

/-! # A chosen simple target for a realizable highest weight -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Realizable
open CategoryTheory
variable {K ι : Type} [Field K] [CharZero K] {D : Datum K ι} {a : ι → ℕ}
  (h : Realizable D a)

/-- A finite simple module with the given highest weight. -/
def simpleModule : WeightModule D := h.simple.choose

instance simple_simpleModule : Simple h.simpleModule := h.simple.choose_spec.1

/-- The same choice in the range where the toral character follows from
the bounded highest relations. Retaining the factorial hypothesis in the
constructor lets the ungraded simplicity instance recover it. -/
def integralSimpleModule (_hf : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0) : WeightModule D :=
  h.simpleModule

variable (hf : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0)

instance simple_integralSimpleModule : Simple (h.integralSimpleModule hf) :=
  h.simple_simpleModule

theorem integralSimpleModule_highest :
    GradedHighest a (h.integralSimpleModule hf) h.simple.choose_spec.2.choose :=
  h.simple.choose_spec.2.choose_spec

end CatLib.QuantumGroup.Lusztig.Realizable
