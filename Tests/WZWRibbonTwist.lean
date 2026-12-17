/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:47:05 +08:00
-/
import CatLib.Modular.WZW.RibbonTwist

/-! # Conformal twists of the root-series construction -/

open CatLib CatLib.WZW CategoryTheory
noncomputable section

example {t : DynkinType} {k : ℕ} (a : Weight t k) :
    a.twist = t.pivotPhase k a.integralLabel * t.cartanPhase k a.integralLabel a.integralLabel :=
  a.twist_eq_phases

example {t : DynkinType} {k : ℕ} [BraidedCategory (t.WeightModules k)]
    (h : t.HighestBraiding k) (a : Weight t k) :
    (t.weightBalancing k).θ.hom.app a.alcoveModule = a.twist • 𝟙 a.alcoveModule :=
  a.alcoveModule_twist h

example (k : ℕ) (a : Weight (.A 1 le_rfl) k) :
    (DynkinType.ambientRibbonA1 k).θ.hom.app a.alcoveRibbonA1 = a.twist • 𝟙 a.alcoveRibbonA1 :=
  a.alcoveRibbonA1_twist

#print axioms DynkinType.balancing_highest
#print axioms Weight.alcoveModule_twist
#print axioms Weight.minusculeRibbon_twist
#print axioms Weight.alcoveRibbonA1_twist
