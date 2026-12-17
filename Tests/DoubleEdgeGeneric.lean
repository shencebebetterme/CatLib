/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:28:44 +08:00
-/
import CatLib.HopfAlgebra.Quantum.DoubleEdgeGeneric

/-! # Generic transport at a double edge in both orientations -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
noncomputable section
variable {k ι : Type} [Field k] (D : Datum k ι) {i j : ι}
  (hij : i ≠ j) (hi : D.A i j = -1) (hj : D.A j i = -2) (n : ℕ)

include hij hi hj in
example : doubleEdgeIdentity D .pos i j n :=
  doubleEdgeTransfer D .pos hij (by norm_num [hi,hj]) n

include hij hi hj in
example : doubleEdgeIdentity D .neg j i n :=
  doubleEdgeTransfer D .neg hij.symm (by norm_num [hi,hj]) n

#print axioms doubleEdgeTransfer
#print axioms Adjoint.divided_power
