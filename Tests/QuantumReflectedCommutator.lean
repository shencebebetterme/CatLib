import CatLib.HopfAlgebra.Quantum.TripleEdgeComm

open CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig

variable {k ι : Type} [Field k] (D : Datum k ι) {i j : ι}

example (hij : i ≠ j) :
    Edge.offImage D .pos i j * Edge.offImage D .neg i j -
      Edge.offImage D .neg i j * Edge.offImage D .pos i j =
    (generic D).coeff j • (Edge.offToral D .neg i j - Edge.offToral D .pos i j) :=
  Edge.offImage_comm D hij

#print axioms Edge.offToral_root
#print axioms Edge.offToral_self
#print axioms RootString.up_lower
#print axioms RootString.mixed_above
#print axioms RootString.mixed_diagonal
#print axioms Edge.offImage_comm
