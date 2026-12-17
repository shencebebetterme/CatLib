/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:51:36 +08:00
-/
module

public import CatLib.Modular.WZW.RibbonProjection
public import CatLib.Modular.WZW.RibbonTwist

/-! # Conformal twists after removing negligible morphisms -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}

theorem projectedMinuscule_twist [BraidedCategory (t.WeightModules k)] (a : Weight t k)
    (ha : a.IsMinuscule) (h : t.HighestBraiding k) :
    (t.projectedRibbon k).θ.hom.app (a.projectedMinuscule ha) =
      a.twist • 𝟙 (a.projectedMinuscule ha) :=
  t.projected_twist k (a.minusculeRibbon ha) a.twist
    (DynkinType.balancing_simple (X := a.minusculeModule ha) h (a.minuscule_gradedHighest ha))

local notation "A₁" => DynkinType.A 1 le_rfl
variable (a : Weight A₁ k)

theorem projectedSimple_A1_twist [BraidedCategory ((A₁).WeightModules k)]
    (h : (A₁).HighestBraiding k) :
    ((A₁).projectedRibbon k).θ.hom.app a.projectedSimple_A1 = a.twist • 𝟙 a.projectedSimple_A1 :=
  (A₁).projected_twist k a.simpleRibbon_A1 a.twist (a.alcoveModule_twist h)

/-- The positive root-series construction has the conformal twist on
each of the surviving A₁ alcove objects in the semisimple quotient. -/
theorem projectedAlcoveA1_twist :
    (DynkinType.projectedRibbonA1 k).θ.hom.app a.projectedAlcoveA1 = a.twist • 𝟙 a.projectedAlcoveA1 :=
  letI := DynkinType.braidingA1 k
  a.projectedSimple_A1_twist (DynkinType.highestBraidingA1 k)

end CatLib.WZW.Weight
