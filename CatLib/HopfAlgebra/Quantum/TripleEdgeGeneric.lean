/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:41:26 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TripleEdgeTransfer
public import CatLib.HopfAlgebra.Quantum.TripleEdgeComm

/-! # Generic transfer at the triple edge, in every divided order -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Edge
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (s : Half) {i j : ι}

theorem tripleEdgeTransfer (hij : i ≠ j) (hm : D.A i j * D.A j i = 3) (n : ℕ) :
    tripleEdgeIdentity D s i j n := by
  apply triple_of_comm D s hij hm _ n
  cases s with
  | pos => exact offImage_comm D hij.symm
  | neg =>
    have he : offImage D .pos j i * offImage D .neg j i -
        offImage D .neg j i * offImage D .pos j i =
        (generic D).coeff i • (offToral D .neg j i - offToral D .pos j i) :=
      offImage_comm D hij.symm
    rw [opposite, ← neg_sub, he,
      ← smul_neg ((generic D).coeff i) (offToral D .neg j i - offToral D .pos j i), neg_sub]

end CatLib.QuantumGroup.Lusztig
