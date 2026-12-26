/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:36:20 +08:00
-/
import CatLib.FusionCategory.Finiteness.ModularDataMultiplicity

/-! # Modular-data coincidences in CatLib's own models -/

noncomputable section
open CategoryTheory CatLib CatLib.TwistedDouble CatLib.MignardSchauenburg
open CatLib.ModularRankModel.Positive
attribute [local instance] braidedFusionRep

section
variable {G : Type} [Group G] [Fintype G] {ω η : G → G → G → ℂˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
  (t : IsAssociatorCocycle η) (m : IsNormalizedAssociator η) (e : LabelDataEquiv ω η)
include e

example : ModularDataEquiv ℂ (repRibbon h n) (repRibbon t m) := e.rep h n t m

example : FusionRulesEquiv ℂ (Rep h n) (Rep t m) :=
  (e.rep h n t m).toSMatrixEquiv.rules (repRibbon_modular h n)

example : ClosedSimpleClasses ℂ (Rep t m) ≃o ClosedSimpleClasses ℂ (Rep h n) :=
  ((e.rep h n t m).toSMatrixEquiv.rules (repRibbon_modular h n)).subcategories

example (i j l : SimpleLabel ω) :
    fusionMultiplicity ℂ (labelModule h n i) (labelModule h n j) (labelModule h n l) =
    fusionMultiplicity ℂ (labelModule t m (e.labels i)) (labelModule t m (e.labels j))
      (labelModule t m (e.labels l)) := e.multiplicity h n t m i j l
end

example : ¬ Function.Injective (modularData.{1} (n := 49)) := not_injective_rank49

example (d : ℕ) : ∃ (r : ℕ) (x : Data.{1} r), Finite (Fiber x) ∧ d < Nat.card (Fiber x) := by
  obtain ⟨r, x, lt⟩ := unbounded_fibers d
  exact ⟨r, x, finite_fiber x, lt⟩

#print axioms CatLib.MignardSchauenburg.exists_order55
#print axioms CatLib.MignardSchauenburg.exists_family
#print axioms CatLib.MignardSchauenburg.not_injective_rank49
#print axioms CatLib.MignardSchauenburg.unbounded_fibers
#print axioms CatLib.ModularRankModel.Positive.finite_fiber
