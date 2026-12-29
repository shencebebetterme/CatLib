/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:54:25 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TraceCategory
public import CatLib.HopfAlgebra.Quantum.SL2.SchurBlocks
public import CatLib.CategoryTheory.Semisimple.SchurComparison
public import CatLib.Models.VerlindeTwo.QuantumRecoupling

/-! # The three Schur generators of the quantum trace quotient

Resolving each identity gives a finite sum of maps factoring through
the three images. Their quantum dimensions certify that none is killed.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Matrix QuantumSL2Generator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "P" => project hq
local notation "L" => TambaraYamagami.Label (ZMod 2)

/-- The images of the regular Weyl modules in the trace quotient. -/
def simpleObject (i : L) : Quotient hq := (P).obj (alcove hq (weight i))

/-- Highest-weight order on the three Tambara–Yamagami labels. -/
def weights : Weight ≃ TambaraYamagami.Label (ZMod 2) :=
  ⟨label, weight, weight_label, label_weight⟩

/-- The three generators of the trace quotient in recoupling coordinates. -/
def generators : SchurGenerators k L (Quotient hq) :=
  (QuantumSL2.Generators.Summand.schurGenerators
    (G := alcoveGenerators hq) («L» := alcoveFamily hq)
    (fun a => (alcove hq a).presentation) (alcove_isSchur hq)
    (fun X => Envelope.resolve X.presentation)).reindex weights

end CatLib.VerlindeTwo.Summand
