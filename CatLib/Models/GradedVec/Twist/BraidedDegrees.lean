/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:21:53 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.BraidedClassification

/-! # The degree map of a braided tensor functor of pointed graded models

Any strong tensor functor maps lines to lines. Its induced homomorphism
on degrees is characterized by those images, and braided linearity implies
preservation of the quadratic form even when the functor is not an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
universe u
variable {k G H J : Type u} [Field k] [CommGroup G] [CommGroup H] [CommGroup J]
variable (v : cocycles G kˣ) (w : cocycles H kˣ)

def degreeMap (F : Vec v ⥤ Vec w) [F.Monoidal] : G →* H :=
  (gradingGroupEquiv w.val.1 (Laws.pentagon w.property)).symm.toMonoidHom.comp
    ((Units.map (Skeleton.monoidHom F)).comp (gradingGroupEquiv v.val.1 (Laws.pentagon v.property)).toMonoidHom)

theorem map_line (F : Vec v ⥤ Vec w) [F.Monoidal] (a : G) :
    Nonempty (F.obj (line k a) ≅ line k (degreeMap v w F a)) := by
  have eq : gradingGroupEquiv w.val.1 (Laws.pentagon w.property) (degreeMap v w F a) =
      Units.map (Skeleton.monoidHom F) (gradingGroupEquiv v.val.1 (Laws.pentagon v.property) a) :=
    (gradingGroupEquiv w.val.1 (Laws.pentagon w.property)).apply_symm_apply _
  have h := congrArg Units.val eq
  change (gradingGroupEquiv w.val.1 (Laws.pentagon w.property) (degreeMap v w F a)).val = Skeleton.monoidHom F
    (gradingGroupEquiv v.val.1 (Laws.pentagon v.property) a).val at h
  rw [gradingGroupEquiv_val, gradingGroupEquiv_val] at h
  apply toSkeleton_eq_toSkeleton_iff.mp
  exact (toSkeleton_eq_toSkeleton_iff.mpr ⟨F.mapIso (fromSkeletonToSkeletonIso _).symm⟩).trans h.symm

theorem line_degree (a b : G) (e : (show Vec v from line k a) ≅ line k b) : a = b := by
  apply (gradingGroupEquiv v.val.1 (Laws.pentagon v.property)).injective
  apply Units.ext
  rw [gradingGroupEquiv_val, gradingGroupEquiv_val]
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩

theorem degreeMap_eq (F : Vec v ⥤ Vec w) [F.Monoidal] (f : G →* H)
    (lines : ∀ a, Nonempty (F.obj (line k a) ≅ line k (f a))) : degreeMap v w F = f := by
  ext a
  exact line_degree w _ _ ((map_line v w F a).some.symm ≪≫ (lines a).some)

theorem degreeMap_eq_of_iso (F F' : Vec v ⥤ Vec w) [F.Monoidal] [F'.Monoidal] (t : F ≅ F') :
    degreeMap v w F = degreeMap v w F' :=
  degreeMap_eq v w F _ (fun a => ⟨t.app _ ≪≫ (map_line v w F' a).some⟩)

@[simp] theorem degreeMap_id : degreeMap v v (𝟭 (Vec v)) = MonoidHom.id G :=
  degreeMap_eq v v _ _ (fun _ => ⟨Iso.refl _⟩)

theorem degreeMap_comp (t : cocycles J kˣ) (F : Vec v ⥤ Vec w) (K : Vec w ⥤ Vec t)
    [F.Monoidal] [K.Monoidal] :
    degreeMap v t (F ⋙ K) = (degreeMap w t K).comp (degreeMap v w F) :=
  degreeMap_eq v t _ _ (fun a => ⟨K.mapIso (map_line v w F a).some ≪≫ (map_line w t K _).some⟩)

theorem degreeMap_isometry :
    letI := twistedBraiding v.property
    letI := twistedBraiding w.property
    ∀ (F : Vec v ⥤ Vec w) [F.Additive] [F.Linear k] [F.Braided] (a : G),
      v.val.2 a a = w.val.2 (degreeMap v w F a) (degreeMap v w F a) := by
  let := twistedBraiding v.property
  let := twistedBraiding w.property
  intro F _ _ _ a
  exact diagonal_of_line_iso v w F a _ (map_line v w F a).some

end CatLib.AbelianThreeCocycle
