/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:34:14 +08:00
-/
import CatLib.HopfAlgebra.Quantum.HighestString
import CatLib.Modular.WZW.HighestStraightening

/-! # Integral characters and simple reflections, including at WZW parameters -/

open CatLib CatLib.WZW CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CategoryTheory
noncomputable section

example {t : DynkinType} {l : ℕ} (a : Weight t l) {X : WeightModule (t.quantumDatum l)}
    [Simple X] {x : X.obj.V} (hx : GradedHighest a.val X x) : X.HasIntegralWeights :=
  hx.hasIntegralWeights a.coord_factorial_ne_zero

variable {k ι : Type} [Field k] {D : Datum k ι} {X : WeightModule D}
  {i : ι} {a : ι → ℤ} {x : X.obj.V} (hx : X.HighestAt i a x)

include hx in
example (hn : x ≠ 0) :
    ∃ m : ℕ, a i = m ∧ X.obj.ρ (dp D .neg i m) x ≠ 0 ∧
      X.LowestAt i (WeightModule.reflectedDegree D i a) (X.obj.ρ (dp D .neg i m) x) ∧
      X.obj.ρ (dp D .pos i m) (X.obj.ρ (dp D .neg i m) x) = x := by
  have hm := (Int.toNat_of_nonneg (hx.nonneg hn)).symm
  exact ⟨_,hm,hx.reflected_ne_zero hm hn,hx.reflected hm,hx.recover hm⟩

include hx in
example {m r : ℕ} (hm : a i = m) (hr : r ≤ m) :
    X.obj.ρ (dp D .pos i r) (X.obj.ρ (dp D .neg i m) x) =
      X.obj.ρ (dp D .neg i (m-r)) x :=
  hx.reverse hm hr

#print axioms GradedHighest.hasIntegralWeights
#print axioms WeightModule.HighestAt.nonneg
#print axioms WeightModule.HighestAt.reflected
#print axioms WeightModule.HighestAt.recover
#print axioms WeightModule.HighestAt.reflected_ne_zero
