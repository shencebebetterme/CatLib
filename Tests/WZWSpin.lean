/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:06:41 +08:00
-/
import CatLib.Modular.WZW.Spin

/-! # Spin-square realizations in every rank B -/

open CatLib CatLib.WZW CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig CategoryTheory
noncomputable section
variable {n k : ℕ} {hn : 2 ≤ n} (a : Weight (.B n hn) k)

example (i : Fin n) : Realizable ((DynkinType.B n hn).quantumDatum k) (Pi.single i 1) :=
  DynkinType.realizable_fundamental_B hn i

example : Realizable ((DynkinType.B 2).quantumDatum 1) (Pi.single 0 1) :=
  DynkinType.realizable_fundamental_B (by decide) _

example : Realizable ((DynkinType.B 5).quantumDatum 2) (Pi.single 3 1) :=
  DynkinType.realizable_fundamental_B (by decide) _

example : ∃ X : (DynkinType.B n hn).WeightModules k, Simple X ∧
    ∃ x : X.obj.V, GradedHighest a.val X x := a.exists_simple_B

#print axioms Spin.realizable_fundamental
#print axioms Weight.highestVector_ne_zero_B
#print axioms Weight.exists_simple_B
