/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:50:03 +08:00
-/
module

import CatLib.Models.VerlindeTwo.TensorAction

/-! # The Weyl relations and their level-two specialization over arbitrary fields -/

open CatLib CatLib.QuantumSL2Generator
noncomputable section
variable {k : Type} [Field k]

example (u : kˣ) (n : ℕ) : QuantumSL2.Relations u (QuantumSL2.Weyl.act u n) :=
  QuantumSL2.Weyl.relations u n

open CatLib.VerlindeTwo
variable {q : k} (hq : IsPrimitiveRoot q 8)

example (a : Weight) : QuantumSL2.Relations (parameter hq) (action q a) :=
  relations hq a

example (a b : Weight) (g : QuantumSL2Generator) :
    tensorRepresentation hq a b (QuantumSL2.gen (parameter hq) g) =
      QuantumSL2.tensor (action q a) (action q b) g :=
  tensorRepresentation_gen hq a b g

#print axioms QuantumSL2.Weyl.relations
#print axioms VerlindeTwo.relations
#print axioms VerlindeTwo.tensorRepresentation_gen
