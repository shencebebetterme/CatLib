/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:24:35 +08:00
-/
import CatLib.Models.SlTwo.FusionOperators

/-! # Testing the two Verlinde families on categorical SU(2) data -/

open Matrix CatLib FusionCenter SlTwo SU2
open scoped Classical MatrixGroups
attribute [local instance] CatLib.SlTwo.SU2.torusLabels
set_option backward.isDefEq.respectTransparency false

local notation "r" k => RecouplingData.ribbon (data k)

example : Algebra.adjoin ℂ (fusionOperators ℂ (r 0)) = ⊤ :=
  adjoin_fusionOperators ℂ _ (data 0).modular

example :
    Algebra.adjoin ℂ {labelMatrix ℂ (labels 1 1),hopfDiagonal ℂ (r 1) (labels 1 1)} = ⊤ :=
  adjoin_fundamental (k := 1) (by decide)

example : labelMatrix ℂ (labels 5 4) * labelMatrix ℂ (labels 5 1) =
    labelMatrix ℂ (labels 5 3) + labelMatrix ℂ (labels 5 5) :=
  labelMatrix_succ 3 (by decide)

example {k : ℕ} (hk : 1 ≤ k) (M : GL (SimpleClass (SU2 k)) ℂ)
    (hm : torusAction k ModularGroup.S = ProjGenLinGroup.mk M) :
    let a := labels k ⟨1,by omega⟩
    M.val * labelMatrix ℂ a = hopfDiagonal ℂ (r k) a * M.val := by
  intro a
  have h := ((torusAction_iff_intertwines hk (torusAction k)).mp rfl).1
  rw [ProjGenLinGroup.onOperators_iff] at h
  exact h M hm

#print axioms Matrix.ProjGenLinGroup.onOperators_iff
#print axioms Matrix.ProjGenLinGroup.onOperators_injective
#print axioms CatLib.FusionCenter.fusion_vacuum_fusion
#print axioms CatLib.FusionCenter.hopf_diagonal_sum
#print axioms CatLib.FusionCenter.adjoin_fusionOperators
#print axioms CatLib.FusionCenter.ribbonProjectiveRepresentationOver_iff_intertwines
#print axioms CatLib.FusionCenter.adjoin_fusion_pair
#print axioms CatLib.SlTwo.SU2.adjoin_fundamental
#print axioms CatLib.SlTwo.SU2.torusAction_iff_intertwines
#print axioms CatLib.SlTwo.SU2.torusAt_iff_intertwines
