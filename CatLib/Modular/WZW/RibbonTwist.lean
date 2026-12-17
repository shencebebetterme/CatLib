/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:45:56 +08:00
-/
module

public import CatLib.Modular.WZW.HighestTwist
public import CatLib.Modular.WZW.RibbonAmbient
public import CatLib.Modular.WZW.AlcoveModule

/-! # Conformal twists in the ribbon ambient category

The highest-weight scalar obtained from the Drinfeld isomorphism
survives restriction to the full ribbon subcategory. For A₁ the
explicit braiding gives this scalar on every alcove object.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}

section
variable [BraidedCategory (t.WeightModules k)] (a : Weight t k)

/-- The WZW normalization of the balancing on a chosen alcove simple. -/
theorem Weight.alcoveModule_twist (h : t.HighestBraiding k) :
    (t.weightBalancing k).θ.hom.app a.alcoveModule = a.twist • 𝟙 a.alcoveModule :=
  DynkinType.balancing_simple h a.alcoveVector_highest

theorem DynkinType.ambientTwist_of_highest (h : t.HighestBraiding k)
    (X : t.RibbonAmbient k) [Simple X.obj] {x : X.obj.obj.V}
    (hx : GradedHighest a.val X.obj x) :
    (t.ambientRibbon k).θ.hom.app X = a.twist • 𝟙 X := by
  apply ObjectProperty.hom_ext
  rw [t.ambientTwist]
  exact balancing_simple h hx

theorem Weight.minusculeRibbon_twist (ha : a.IsMinuscule) (h : t.HighestBraiding k) :
    (t.ambientRibbon k).θ.hom.app (a.minusculeRibbon ha) = a.twist • 𝟙 (a.minusculeRibbon ha) := by
  have : Simple (a.minusculeRibbon ha).obj := inferInstanceAs (Simple (a.minusculeModule ha))
  exact DynkinType.ambientTwist_of_highest a h _ (a.minuscule_gradedHighest ha)

end

namespace Weight
local notation "A₁" => DynkinType.A 1 le_rfl
variable (a : Weight A₁ k)

theorem simpleRibbon_A1_twist [BraidedCategory ((A₁).WeightModules k)]
    (h : (A₁).HighestBraiding k) :
    ((A₁).ambientRibbon k).θ.hom.app a.simpleRibbon_A1 = a.twist • 𝟙 a.simpleRibbon_A1 := by
  have : Simple a.simpleRibbon_A1.obj := a.simple_simpleModule a.realizable_A
  exact DynkinType.ambientTwist_of_highest a h _ a.alcoveVector_highest

/-- At every A₁ level the root series and the spherical pivot recover
the positive-exponent conformal twist in the ribbon category. -/
theorem alcoveRibbonA1_twist :
    (DynkinType.ambientRibbonA1 k).θ.hom.app a.alcoveRibbonA1 = a.twist • 𝟙 a.alcoveRibbonA1 :=
  letI := DynkinType.braidingA1 k
  a.simpleRibbon_A1_twist (DynkinType.highestBraidingA1 k)

end Weight
end CatLib.WZW
