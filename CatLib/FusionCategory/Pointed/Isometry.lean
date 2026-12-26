/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:00:34 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.PreMetricIdentification

/-! # Lifting isometries of the actual groups of invertible objects

We can use either a graded target or a second abstract category. The label
groups need not be given by presentations in the universe of the field.
-/

public section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory AbelianThreeCocycle
universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type v} [Category.{u} C] [PointedFusionCategory k C] [BraidedCategory C]
    {D : Type w} [Category.{u} D] [PointedFusionCategory k D] [BraidedCategory D]

/-- Lift an isometry with the diagonal of a specified abelian cocycle. -/
theorem equivalent_of_form {H : Type u} [CommGroup H] (w : cocycles H kˣ)
    (f : H ≃* (Skeleton C)ˣ)
    (hf : letI := finiteUnits k C
          ∀ a, (fusionForm k C).q (f a) = w.val.2 a a) :
    letI := GradedVec.twistedBraiding w.property
    Nonempty (LinearBraidedEquivalence k C (Vec w)) := by
  let := finiteUnits k C
  let := GradedVec.twistedBraiding w.property
  obtain ⟨G,gp,fin,u,⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence k C
  let := GradedVec.twistedBraiding u.property
  obtain ⟨e,t⟩ := fusionForm_of_presentation u E
  let s := e.trans f.symm
  have hs (a : G) : u.val.2 a a = w.val.2 (s a) (s a) := by
    rw [t, ← hf]
    simp [s]
  exact ⟨E.symm.trans (equivalenceOfIsometry u w s hs)⟩

/-- An isometry between the intrinsic self-braiding forms gives a linear
braided equivalence of the pointed fusion categories. -/
theorem equivalent_of_isometry (e : (Skeleton C)ˣ ≃* (Skeleton D)ˣ)
    (he : letI := finiteUnits k C
          letI := finiteUnits k D
          ∀ a, (fusionForm k C).q a = (fusionForm k D).q (e a)) :
    Nonempty (LinearBraidedEquivalence k C D) := by
  let := finiteUnits k C
  let := finiteUnits k D
  obtain ⟨H,gp,fin,w,⟨F⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence k D
  let := GradedVec.twistedBraiding w.property
  obtain ⟨f,t⟩ := fusionForm_of_presentation w F
  obtain ⟨E⟩ := equivalent_of_form w (f.trans e.symm) (fun a => by
    rw [he, MulEquiv.trans_apply, e.apply_symm_apply, t])
  exact ⟨E.trans F⟩

end CatLib.PointedBraiding
