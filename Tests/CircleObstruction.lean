/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:17:01 +08:00
-/
import CatLib.FusionCategory.Grading.CircleObstruction

/-! Circle-valued data determine when a fixed relative multiplication admits associators. -/

open CategoryTheory CatLib CatLib.PicardMultiplication
noncomputable section
variable {G : Type} [Group G] [Finite G] {B : Type 1} [Category.{0} B]
    [FusionCategory ℂ B] {P : PicardMultiplication ℂ G B}

example {a : P.Reassociation} (h : P.CompatibleReassociation a) :
    h.circleDefect.cohomologyClass = 0 ↔ Nonempty P.CoherentReassociation := by
  rw [← circleObstruction₄_eq h.hasReassociation h, circleObstruction₄_eq_zero_iff]

example (a b : P.CoherentReassociation) :
    ∃ (z : G → G → G → Circle) (hz : IsAssociatorCocycle z),
      ∃ q, P.TensoratorCommutes (a.twist (hz.map Circle.toUnits)).val b.val q := by
  let := a.circleTorsor
  obtain ⟨z,hz,_,h⟩ := (a.circle_vadd_eq_iff a b (b.classOf -ᵥ a.classOf)).mp
    (vsub_vadd b.classOf a.classOf)
  exact ⟨z,hz,h⟩
