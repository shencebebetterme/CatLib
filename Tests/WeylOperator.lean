/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:40:01 +08:00
-/
import CatLib.HopfAlgebra.Quantum.WeylOperator
import CatLib.Modular.WZW.HighestStraightening

/-! # Quantum reflections on integrable modules and WZW simple labels -/

open CatLib CatLib.WZW CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CategoryTheory
open CatLib.QuantumGroup.Lusztig.WeightModule
noncomputable section

example {t : DynkinType} {l : ℕ} (a : Weight t l) {X : WeightModule (t.quantumDatum l)}
    [Simple X] {x : X.obj.V} (hx : GradedHighest a.val X x) (i : Fin t.rank) :
    Weyl.equiv X i (hx.hasIntegralWeights a.coord_factorial_ne_zero) x =
      X.obj.ρ (dp (t.quantumDatum l) .neg i (a.val i)) x := by
  have h : X.HighestAt i (fun j => (a.val j : ℤ)) x :=
    ⟨hx.integralWeight a.coord_factorial_ne_zero, hx.killed i⟩
  exact Weyl.highest h rfl

variable {k ι : Type} [Field k] {D : Datum k ι} {X Y : WeightModule D}
  (i : ι) (hx : X.HasIntegralWeights) (hy : Y.HasIntegralWeights)

example (f : X ⟶ Y) (x : X.obj.V) :
    f.val.hom.hom (Weyl.equiv X i hx x) = Weyl.equiv Y i hy (f.val.hom.hom x) :=
  Weyl.natural i f x

example (a : ι → ℤ) (x : X.obj.V) (hne : x ≠ 0) (ha : X.p.proj a x = x) :
    ∃ y : X.obj.V, y ≠ 0 ∧ X.p.proj (reflectedDegree D i a) y = y :=
  ⟨Weyl.equiv X i hx x, (map_ne_zero_iff _ (Weyl.equiv X i hx).injective).mpr hne,
    Weyl.reflected i ha⟩

#print axioms dp_straightening_opposite
#print axioms LowestAt.recover
#print axioms IntegralWeight.depth_bound
#print axioms weyl_convolution
#print axioms Weyl.detect
#print axioms Weyl.equiv
#print axioms Weyl.natural
#print axioms Weyl.square
