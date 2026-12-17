/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:05:11 +08:00
-/
import CatLib.Models.WZW.A1Supported

/-! # From the fundamental tensor rule to A₁ ribbon fusion -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section
variable (k : ℕ) (a b c : Weight (.A 1) k)

example : a.projectedAlcoveA1ᘁ ≅ a.projectedAlcoveA1 := A1Step.dualIso k a

example : RibbonFusionCategory ℂ (A1Step.Supported k) := inferInstance

example : Nat.card (SimpleClass (A1Step.Supported k)) = k+1 := A1Step.rank k

example : Simple (A1Step.line k a) := inferInstance

example : (A1Step.labels k a).rep ≅ A1Step.line k a := A1Step.lineIso k a

example : Module.finrank ℂ (A1Step.line k c ⟶ A1Step.line k a ⊗ A1Step.line k b) =
    SlTwo.fusionCoeff k (a.val 0) (b.val 0) (c.val 0) :=
  A1Step.multiplicity k a b c

example : ((RibbonCategory.ribbon (C := A1Step.Supported k)).trace
    (𝟙 (A1Step.line k a))).asHom = (a.qdim : ℂ) • 𝟙 (𝟙_ (A1Step.Supported k)) :=
  A1Step.trace_line k a

example : (RibbonCategory.ribbon (C := A1Step.Supported k)).θ.hom.app
    (A1Step.line k a) = a.twist • 𝟙 (A1Step.line k a) :=
  A1Step.twist_line k a

#print axioms FusionTable.PathRule.finrank_map
#print axioms Weight.simpleModuleDualIso_A1
#print axioms A1Step.zeroIso
#print axioms A1Step.ribbonFusion
#print axioms A1Step.multiplicity
#print axioms A1Step.trace_line
#print axioms A1Step.twist_line
