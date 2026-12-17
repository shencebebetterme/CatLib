/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:11:09 +08:00
-/
import CatLib.HopfAlgebra.Quantum.ShortWeights

/-! # Rank-one identities using the integral grading -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
noncomputable section
variable {k ι : Type} [Field k] {D : Datum k ι} (X : WeightModule D)
  (h : ∀ b j, -2 ≤ X.p.degree b j ∧ X.p.degree b j ≤ 2)
  {a : ι → ℤ} {x : X.obj.V} (hx : X.p.proj a x = x)
  (i : ι) (he : X.obj.ρ (dp D .pos i 1) x = 0)

include hx he in
example (hi : a i = 1) :
    X.obj.ρ (dp D .pos i 1) (X.obj.ρ (dp D .neg i 1) x) = x :=
  X.raise_lower hx i hi he

include h hx he in
example (hi : a i = 0) : X.obj.ρ (dp D .neg i 1) x = 0 :=
  X.lower_zero_of_raise_zero h hx i hi he

#print axioms WeightModule.dp_vanish_of_degree
#print axioms WeightModule.raise_lower
#print axioms WeightModule.lower_zero_of_raise_zero
