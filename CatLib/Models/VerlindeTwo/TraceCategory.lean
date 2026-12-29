/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:08:01 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorWords
public import CatLib.HopfAlgebra.Quantum.SL2.DirectSums

/-! # The trace category of tensor-generated quantum modules

Objects are summands of finite sums of tensor words in the alcove
modules. Morphisms intertwine the generators, every divided power
and the integer weights. We take the actual categorical quotient of
these hom spaces by the quantum trace radical.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CategoryTheory Matrix QuantumSL2Generator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8)

/-- The level-two tensor envelope specializes the general based-module construction. -/
abbrev Summand := QuantumSL2.Generators.Summand (alcoveGenerators hq)

namespace Summand
abbrev qtrace := QuantumSL2.Generators.Summand.qtrace (alcoveGenerators hq)
abbrev Quotient := (qtrace hq).Quot
abbrev project := (qtrace hq).project

abbrev alcove (a : Weight) : Summand hq :=
  QuantumSL2.Generators.Summand.generator (alcoveGenerators hq) a

end Summand
end CatLib.VerlindeTwo
