/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:57:38 +08:00
-/
import CatLib.Models.WZW.WeylLift

open CatLib CategoryTheory MonoidalCategory CatLib.WZW DynkinType
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000
variable (t : DynkinType) (k : ℕ)

example (a : Weight t k) : IsWeylModule a.integrableModule := a.levelBound.weyl

example (a b : Weight t k) (h : t.level a.val + t.level b.val ≤ k) :
    HasBothWeylFiltrations (a.integrableModule ⊗ b.integrableModule) :=
  (LevelBound.tensor a b h).bothFiltrations

example (X : (t.longestAction k).AlcoveTensors) (d : Indecomposable X)
    (nz : ((t.longestAction k).alcoveRibbon.trace (𝟙 X)).asHom ≠ 0) :
    HasBothWeylFiltrations X.obj.obj.obj := LongestAction.survivor_bothFiltrations d nz

example (X : AlcoveQuotient t k) :
    ∃ Y : (t.longestAction k).AlcoveTensors, HasBothWeylFiltrations Y.obj.obj.obj ∧
      Nonempty ((alcoveProjection t k).obj Y ≅ X) := exists_weyl_lift t k X

example : (filteredComparison t k ⋙ alcoveComparison t k).IsEquivalence := inferInstance
example : (filteredComparison t k ⋙ alcoveComparison t k).Linear ℂ := inferInstance

#print axioms simple_highest_orbit
#print axioms LevelBound.weyl
#print axioms LevelBound.bothFiltrations
#print axioms LongestAction.survivor_bothFiltrations
#print axioms exists_weyl_retract
#print axioms exists_weyl_lift
#print axioms filteredComparison_equivalence
#print axioms filteredComparison_linear
