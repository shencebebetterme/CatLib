/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:45:48 +08:00
-/
import CatLib.BraidGroup.Hecke.Wenzl.Subfactor
import CatLib.OperatorAlgebra.Subfactor.VonNeumann

open CatLib CatLib.HeckeAlgebra CatLib.HeckeAlgebra.Wenzl

variable {k l : ℕ} [NeZero l] (hl : 3 ≤ l) (hk : 2 ≤ k) (hkl : k + 2 ≤ l)

include hk hkl in
example : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (M N : VonNeumannAlgebra H), N ≤ M ∧ M.IsIIOneFactor ∧
      M.IsHyperfinite ∧ N.IsIIOneFactor ∧ N.IsHyperfinite ∧
      VonNeumannAlgebra.jonesIndex N M =
        ENNReal.ofReal (Real.sin (Real.pi * k / l) ^ 2 / Real.sin (Real.pi / l) ^ 2) := by
  have hl : 3 ≤ l := by omega
  have ht := limitTrace_markov hl (by omega : 1 ≤ k) (by omega)
  obtain ⟨H, _, _, _, _, _, M, N, _, _, _, hM, hMf, _, hle, hN, hNf, hd⟩ :=
    exists_gns_subfactor.{0} hl hk hkl ht.1 ht.2
  exact ⟨H, _, _, _, M, N, hle, hM, hMf, hN, hNf, hd⟩

#print axioms CatLib.HeckeAlgebra.Wenzl.jonesIndex_of_towerGNS
#print axioms CatLib.Subfactor.Basis.jonesIndex_eq_index
