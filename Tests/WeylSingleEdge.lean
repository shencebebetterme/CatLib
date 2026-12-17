/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:14:22 +08:00
-/
import CatLib.HopfAlgebra.Quantum.WeylSingleEdge

/-! # Divided generator transport and simply laced braid relations -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CatLib.QuantumGroup.Lusztig.WeightModule
noncomputable section
variable {k ι : Type} [Field k] {D : Datum k ι} {X : WeightModule D}
  (hX : X.HasIntegralWeights) {i j : ι}

example (hi : D.A i j = -1) (hj : D.A j i = -1) (s : Half) (n : ℕ) (x : X.obj.V) :
    Weyl.word X hX [j,i,j] (X.obj.ρ (dp D s i n) x) =
      X.obj.ρ (reflectedDP D j s j n) (Weyl.word X hX [j,i,j] x) :=
  (Weyl.Transfers.single hX hi hj).opposite s n x

example (hij : i ≠ j) (hm : D.A i j * D.A j i ≤ 1) :
    Weyl.word X hX (D.braidWord i j) = Weyl.word X hX (D.braidWord j i) :=
  (Weyl.Transfers.of_simply_laced hX hij hm).braid hij (by omega)

#print axioms Weyl.Transfers.single
#print axioms Weyl.Transfers.move
#print axioms Weyl.Transfers.braid
#print axioms Weyl.braid_single
