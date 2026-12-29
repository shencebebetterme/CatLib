/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:01:12 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.QuantumPlane
public import CatLib.Models.VerlindeTwo.Weights

/-! # Divided-power data on the level-two alcove -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CatLib.QuantumSL2 QuantumGroup

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8) (a b : Weight)

/-- Specialization on one Weyl module. Only orders zero, one and two survive. -/
def dividedPower (d : RootOperator) (n : ℕ) := normalizedPower (parameter hq) (action q a d.gen) n

/-- Specialization on the tensor product using its integral coproduct. -/
def pairDividedPower (d : RootOperator) (n : ℕ) :=
  dividedSum (parameter hq) (firstTerm q a b d) (secondTerm q a b d) n

/-- The divided-power data on a single alcove module. -/
def dividedAction : DividedOperators k (BasisIndex a) where
  ops := action q a
  t := dividedPower hq a
  wt := basisWeight a

/-- The agreement with the Weyl module includes every divided power and the grading. -/
theorem dividedAction_eq_weyl :
    dividedAction hq a = Weyl.moduleData (parameter hq) (highest a) := by
  unfold dividedAction dividedPower
  rw [action_eq_weyl hq]
  rfl

theorem dividedAction_normalized : (dividedAction hq a).IsNormalized (parameter hq) :=
  fun _ _ => rfl

/-- The integral coproduct agrees with the ordered quantum-plane expansion. -/
theorem tensor_dividedAction (d : RootOperator) (n : ℕ) :
    (DividedOperators.tensor (parameter hq) (dividedAction hq a) (dividedAction hq b)).t d n =
      pairDividedPower hq a b d n :=
  DividedOperators.tensor_normalized _ _ _ d (dividedAction_normalized hq a)
    (dividedAction_normalized hq b) n

end CatLib.VerlindeTwo
