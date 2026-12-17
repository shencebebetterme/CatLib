/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:50:27 +08:00
-/
import CatLib.Modular.WZW.TypeBSpinExterior

/-! # The spin character of the odd orthogonal family -/

open CatLib.WZW TypeB
noncomputable section
variable {n k : ℕ} (hn : 2 ≤ n)
local notation "T" => DynkinType.B n hn

example (hk : 1 ≤ k) (a : Weight (T) (k+1)) :
    (T).probeValue k (spin hn hk).integrableModule a.val =
      ∏ j, (halfLetter hn k a.val j + (halfLetter hn k a.val j)⁻¹) :=
  spin_probe hn hk a.val

example (hk : 2 ≤ k) (s : Fin (n+1)) :
    (T).probeValue k (spin hn (show 1 ≤ k by omega)).integrableModule
      (exterior hn hk s.val).val = ∏ i ∈ Finset.univ.erase s, (missingCos hn k i : ℂ) :=
  spin_probe_exterior hn hk s

#print axioms TypeB.step_permutation
#print axioms TypeB.spinEquiv
#print axioms TypeB.spin_twice
#print axioms TypeB.spin_probe
#print axioms TypeB.spin_probe_exterior
