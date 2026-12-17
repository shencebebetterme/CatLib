/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:36:28 +08:00
-/
import CatLib.HopfAlgebra.Quantum.TripleEdgeGeneric

/-! # Triple-edge reduction over the generic coefficient field -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig

noncomputable section
variable {k ι : Type} [Field k] (D : Datum k ι) {i j : ι}

example (s : Half) (hij : i ≠ j) (hm : D.A i j * D.A j i = 3)
    (hc : Edge.offImage D s j i * Edge.offImage D (Edge.opposite s) j i -
      Edge.offImage D (Edge.opposite s) j i * Edge.offImage D s j i =
      (generic D).coeff i •
        (Edge.offToral D (Edge.opposite s) j i - Edge.offToral D s j i))
    (n : ℕ) : tripleEdgeIdentity D s i j n :=
  Edge.triple_of_comm D s hij hm hc n

example (hij : i ≠ j) (hi : D.A i j = -3) (hj : D.A j i = -1) (n : ℕ) :
    tripleEdgeIdentity D .pos i j n :=
  tripleEdgeTransfer D .pos hij (by norm_num [hi,hj]) n

example (hij : i ≠ j) (hi : D.A i j = -3) (hj : D.A j i = -1) (n : ℕ) :
    tripleEdgeIdentity D .neg j i n :=
  tripleEdgeTransfer D .neg hij.symm (by norm_num [hi,hj]) n

#print axioms tripleEdgeTransfer
#print axioms Edge.Middle.reflection
