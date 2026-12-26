/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:00:34 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.PreMetricIdentification
import Canon.Lemmas.TensorCat.SimpleGroup.Additional

/-! # Lifting isometries of the actual groups of invertible objects

We can use either a graded target or a second abstract category. The label
groups need not be given by presentations in the universe of the field.
-/

public section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory AbelianThreeCocycle QuantumTopology
universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type v} [Category* C] [PointedFusionCategory k C] [BraidedCategory C]
    {D : Type w} [Category* D] [PointedFusionCategory k D] [BraidedCategory D]

/-- A specified identification of a group of degrees with the group of
invertible objects is realized on the given lines exactly when isometric. -/
theorem exists_equivalence_on_lines_iff {H : Type u} [CommGroup H] (w : cocycles H kˣ)
    (f : H ≃* (Skeleton C)ˣ) :
    letI := finiteUnits k C
    letI := GradedVec.twistedBraiding w.property
    (∃ E : LinearBraidedEquivalence k C (Vec w),
      ∀ a, Nonempty (E.equiv.functor.obj (rep (f a)) ≅ GradedVec.line k a)) ↔
      ∀ a, (fusionForm k C).q (f a) = w.val.2 a a := by
  let := finiteUnits k C
  let : Finite H := Finite.of_equiv _ f.symm.toEquiv
  let := GradedVec.twistedBraiding w.property
  have t := exists_equivalence_on_simples_iff
    (q := fun a => (fusionForm k C).q (f a)) (r := fun a => w.val.2 a a)
    ((units_groupOfSimples k C).comp_mulEquiv f) (line_groupOfSimples w)
    (fun a => self_fusionForm k C (f a)) (self_line w) (MulEquiv.refl H)
  exact t.trans (forall_congr' fun _ => eq_comm)

/-- Lift an isometry with the diagonal of a specified abelian cocycle. -/
theorem equivalent_of_form {H : Type u} [CommGroup H] (w : cocycles H kˣ)
    (f : H ≃* (Skeleton C)ˣ)
    (hf : letI := finiteUnits k C
          ∀ a, (fusionForm k C).q (f a) = w.val.2 a a) :
    letI := GradedVec.twistedBraiding w.property
    Nonempty (LinearBraidedEquivalence k C (Vec w)) :=
  ((exists_equivalence_on_lines_iff w f).mpr hf).nonempty

/-- Homomorphisms of the groups of invertible classes lift precisely
when they preserve self-braiding. The group map may have a kernel. -/
theorem exists_functor_on_units_iff (f : (Skeleton C)ˣ →* (Skeleton D)ˣ) :
    letI := finiteUnits k C
    letI := finiteUnits k D
    (∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided),
      ∀ a, Nonempty (F.obj (rep a) ≅ rep (f a))) ↔
      ∀ a, (fusionForm k C).q a = (fusionForm k D).q (f a) := by
  let := finiteUnits k C
  let := finiteUnits k D
  exact (exists_functor_on_simples_iff (q := (fusionForm k C).q) (r := (fusionForm k D).q)
    (units_groupOfSimples k C) (units_groupOfSimples k D) (self_fusionForm k C)
    (self_fusionForm k D) f).trans (forall_congr' fun _ => eq_comm)

/-- The lift may be required to act by the specified isometry on all
invertible classes. No identification of the two hom universes is needed. -/
theorem exists_equivalence_on_units_iff (e : (Skeleton C)ˣ ≃* (Skeleton D)ˣ) :
    letI := finiteUnits k C
    letI := finiteUnits k D
    (∃ E : LinearBraidedEquivalence k C D,
      ∀ a, Nonempty (E.equiv.functor.obj (rep a) ≅ rep (e a))) ↔
      ∀ a, (fusionForm k C).q a = (fusionForm k D).q (e a) := by
  let := finiteUnits k C
  let := finiteUnits k D
  exact (exists_equivalence_on_simples_iff (q := (fusionForm k C).q) (r := (fusionForm k D).q)
    (units_groupOfSimples k C) (units_groupOfSimples k D) (self_fusionForm k C)
    (self_fusionForm k D) e).trans (forall_congr' fun _ => eq_comm)

/-- An isometry between the intrinsic self-braiding forms gives a linear
braided equivalence of the pointed fusion categories. -/
theorem equivalent_of_isometry (e : (Skeleton C)ˣ ≃* (Skeleton D)ˣ)
    (he : letI := finiteUnits k C
          letI := finiteUnits k D
          ∀ a, (fusionForm k C).q a = (fusionForm k D).q (e a)) :
    Nonempty (LinearBraidedEquivalence k C D) :=
  ((exists_equivalence_on_units_iff e).mpr he).nonempty

/-- Classification on the two actual skeletons, also when their object
and morphism universes differ. -/
theorem braided_equivalent_iff_isometry :
    letI := finiteUnits k C
    letI := finiteUnits k D
    Nonempty (LinearBraidedEquivalence k C D) ↔
      Nonempty ((fusionForm k C).asQuadraticMap.IsometryEquiv
        (fusionForm k D).asQuadraticMap) := by
  let := finiteUnits k C
  let := finiteUnits k D
  rw [PreMetricForm.isometry_iff]
  constructor
  · rintro ⟨E⟩
    obtain ⟨e,_,h⟩ := simple_isometry_of_equivalence
      (q := (fusionForm k C).q) (r := (fusionForm k D).q) (units_groupOfSimples k C)
      (units_groupOfSimples k D) (self_fusionForm k C) (self_fusionForm k D) E
    exact ⟨e,h⟩
  · rintro ⟨e,h⟩
    exact equivalent_of_isometry e (fun a => (h a).symm)

end CatLib.PointedBraiding
