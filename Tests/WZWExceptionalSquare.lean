/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:14:43 +08:00
-/
import CatLib.Modular.WZW.ExceptionalSquare

/-! # Exterior tensor from an end node and the third E₇ label -/

open CatLib CatLib.WZW CatLib.WZW.DynkinType CatLib.QuantumGroup
open CatLib.QuantumGroup.Lusztig CategoryTheory
noncomputable section

example {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] {D : Datum K ι}
    {X : WeightModule D} {x : X.obj.V} {i : ι}
    (hx : GradedHighest (Pi.single i 1) X x)
    (h : ∀ b j, -2 ≤ X.p.degree b j ∧ X.p.degree b j ≤ 2) (μ : ι → ℕ)
    (hμ : fundamentalDegree i + (fundamentalDegree i + displacement D .neg i 1) =
      fun j => (μ j : ℤ)) :
    Realizable D μ :=
  ⟨_, _, hx.endNode h μ hμ⟩

example {k : ℕ} (hk : 1 ≤ k) : ∃ X : E₇.WeightModules k, Simple X ∧
    ∃ x : X.obj.V, GradedHighest (Pi.single 2 1) X x :=
  (realizable_E₇_two hk).simple

#print axioms GradedHighest.endNode
#print axioms DynkinType.realizable_E₇_two
