/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:10:30 +08:00
-/
import CatLib.HopfAlgebra.Quantum.WeylInverse

/-! # Reversed divided adjoints and inverse conjugation -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CatLib.QuantumGroup.Lusztig.WeightModule
noncomputable section
variable {k ι : Type} [Field k] {D : Datum k ι} {X : WeightModule D} {i j : ι}

example (hij : i ≠ j) (s : Half) (n r : ℕ) (hr : n * D.mult i j < r) :
    reverseAdjoint D s i (n * D.mult i j) (dp D s j n) r = 0 :=
  reverseAdjoint_vanish D s i _ _ (higherSerre D s hij n) r hr

example (hX : X.HasIntegralWeights) (hij : i ≠ j) (n : ℕ) :
    (Weyl.equiv X i hX).symm.conj (X.obj.ρ (dp D .neg j n)) =
      X.obj.ρ (reverseAdjoint D .neg i (n * D.mult i j) (dp D .neg j n) (n * D.mult i j)) := by
  apply (Weyl.equiv X i hX).conj.injective
  rw [LinearEquiv.conj_conj_symm, Weyl.conj_reverse i hij]

#print axioms choose_alternating_inner
#print axioms reverseAdjoint_expansion
#print axioms reverseAdjoint_vanish
#print axioms Weyl.conj_reverse
