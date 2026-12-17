/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:12:52 +08:00
-/
import CatLib.HopfAlgebra.Quantum.SingleEdgeAdjoint
import CatLib.HopfAlgebra.Quantum.EdgeWord
import CatLib.Modular.WZW.QuantumDatum

open CatLib QuantumGroup QuantumGroup.Lusztig WZW

local notation "D" => DynkinType.quantumDatum (DynkinType.A 2) 1

-- At level one the local quantum factorial vanishes at order four.
example (s : Half) : higherAdjoint D s 1 4 (dp D s 0 4) 4 =
    reverseAdjoint D s 0 4 (dp D s 1 4) 4 :=
  singleEdgeAdjoint D s (i := 0) (j := 1) (by decide) (by decide) 4

example : (D).braidWord 0 1 = [0,1,0] := by decide

example : (DynkinType.G₂.quantumDatum 1).braidWord 0 1 = [1,0,1,0,1,0] := by decide

#print axioms SingleEdge.top
#print axioms SingleEdge.transfer
#print axioms singleEdgeAdjoint
