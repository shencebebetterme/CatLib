/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 12:44:29 +08:00
-/
module

public import CatLib.FusionRing.Grading.SupportMap

/-! # Grading groups depend only on the support of multiplication

A relabeling preserving the nonzero coefficients identifies all
group gradings and the universal grading groups. The ambient rings may
be unrelated. Neither a unit basis element nor a finite basis is needed.
-/

@[expose] public section
namespace CatLib.PositiveBasis
variable {ι κ A D G : Type*} [Ring A] [Ring D] [Group G]
    {B : PositiveBasis ι A} {E : PositiveBasis κ D}
    (e : ι ≃ κ)
    (support : ∀ i j l, B.coeff i j l ≠ 0 ↔ E.coeff (e i) (e j) (e l) ≠ 0)

/-- A change of labels identifies all gradings by a given group. -/
def gradingCongr (G : Type*) [Group G] : B.Grading G ≃ E.Grading G where
  toFun d := d.comapLabels e.symm (fun _ _ _ h => (support _ _ _).mpr
    (by simpa only [Equiv.apply_symm_apply] using h))
  invFun d := d.comapLabels e (fun i j r => (support i j r).mp)
  left_inv d := by cases d; simp [Grading.comapLabels]
  right_inv d := by cases d; simp [Grading.comapLabels]

/-- A lift splits as soon as the proposed inverse works on the original labels. -/
theorem Grading.lift_leftInverse (d : B.Grading G) (p : G →* B.UniversalGradingGroup)
    (h : ∀ i, p (d.degree i) = B.universalGrading.degree i) :
    Function.LeftInverse p (d.lift B) := by
  have eq : p.comp (d.lift B) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    exact (congrArg p (d.lift_degree B i)).trans (h i)
  exact fun x => DFunLike.congr_fun eq x

/-- The universal grading groups are canonically identified under the same
change of labels. -/
def universalGradingCongr : B.UniversalGradingGroup ≃* E.UniversalGradingGroup := by
  let f := (gradingCongr e support _).symm E.universalGrading
  let g := gradingCongr e support _ B.universalGrading
  refine { (f.lift B) with
    invFun := g.lift E
    left_inv := f.lift_leftInverse (g.lift E) ?_
    right_inv := g.lift_leftInverse (f.lift B) ?_ }
  · intro i
    exact (g.lift_degree E (e i)).trans
      (congrArg B.universalGrading.degree (e.symm_apply_apply i))
  · intro i
    exact (f.lift_degree B (e.symm i)).trans
      (congrArg E.universalGrading.degree (e.apply_symm_apply i))

theorem universalGradingCongr_toMonoidHom :
    (universalGradingCongr e support).toMonoidHom =
      universalGradingMap (B := B) (E := E) e (fun i j r => (support i j r).mp) := rfl

theorem universalGradingCongr_degree (i : ι) :
    universalGradingCongr e support (B.universalGrading.degree i) =
      E.universalGrading.degree (e i) :=
  universalGradingMap_degree (B := B) (E := E) e (fun i j r => (support i j r).mp) i

/-- Lifts remain compatible as homomorphisms on the whole universal group. -/
theorem lift_universalGradingCongr (d : B.Grading G) :
    ((gradingCongr e support G d).lift E).comp (universalGradingCongr e support).toMonoidHom =
      d.lift B := by
  rw [universalGradingCongr_toMonoidHom, lift_comapLabels]
  exact congrArg (Grading.lift B) ((gradingCongr e support G).symm_apply_apply d)

end CatLib.PositiveBasis
