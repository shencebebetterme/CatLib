/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:49:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.WeylTensor
public import CatLib.Models.VerlindeTwo.TensorAction

/-! # The coproduct on the three level-two generators -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CatLib.QuantumSL2
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] (q : k)

theorem tensor_action (a b : Weight) :
    tensor (action q a) (action q b) = pairAction q a b := rfl

variable (a b : Weight) (d : RootOperator)

abbrev firstTerm := Operators.firstTerm (action q a) (action q b) d

abbrev secondTerm := Operators.secondTerm (action q a) (action q b) d

theorem pairAction_eq_add :
    pairAction q a b d.gen = firstTerm q a b d + secondTerm q a b d :=
  Operators.tensor_root _ _ _

end CatLib.VerlindeTwo
