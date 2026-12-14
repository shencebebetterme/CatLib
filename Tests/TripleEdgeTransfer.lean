import CatLib.HopfAlgebra.Quantum.TripleEdgeTransfer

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

#print axioms Edge.triple_of_comm
#print axioms Edge.Middle.reflection
