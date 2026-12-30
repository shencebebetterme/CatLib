/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:02:23 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.PreMetricIdentification
public import CatLib.Models.FiniteVectorSpaces

/-! # A braided fiber functor for a pointed category with trivial quadratic form

For EGNO 9.9.24, the classification of 8.4.12 lifts the trivial degree homomorphism
to an actual braided tensor functor. This proof works in arbitrary characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} [Field k]

/-- A quadratic form with multiplicative polarization sends the identity to one. -/
theorem PreMetricForm.q_one {G : Type*} [CommGroup G] [Finite G] (Q : PreMetricForm k G) : Q.q 1 = 1 := by
  have h := Q.polar_mul 1 1 1
  simp only [one_mul] at h
  have hp : polarization Q.q 1 1 = 1 := (mul_eq_left.mp h.symm)
  simpa [polarization] using hp

/-- Vector spaces have one simple isomorphism class, represented by their tensor unit. -/
@[instance_reducible] def FiniteVectorSpaces.pointedFusion (k : Type u) [Field k] : PointedFusionCategory k (FGModuleCat.{u} k) := by
  let := FusionCategory.ofExisting k (FGModuleCat.{u} k)
  apply PointedFusionCategory.ofExisting
  intro X s
  obtain ⟨e⟩ := FiniteVectorSpaces.line_iso_simple k X
  exact isTensorInvertible_unit.of_iso e

namespace PointedBraidedFusion
variable [IsAlgClosed k]

/-- The trivial group homomorphism out of the source preserves the quadratic forms.
Fullness supplies an actual functor representing the resulting arrow. -/
theorem nonempty_arrow_of_trivial_form (C D : PointedBraidedFusion k)
    (h : ∀ g, ((classification k).functor.obj C).form.q g = 1) : Nonempty (Arrow C D) := by
  let F := (classification k).functor
  let a : F.obj C ⟶ F.obj D := ⟨1, fun g => (h g).trans (F.obj D).form.q_one.symm⟩
  exact ⟨Quotient.out (F.preimage a)⟩

end PointedBraidedFusion
open PointedBraidedFusion GradedVec AbelianThreeCocycle
variable (k) [IsAlgClosed k] {C : Type v} [Category.{u} C] [PointedFusionCategory k C] [BraidedCategory C]

/-- EGNO 9.9.24. Triviality of the intrinsic self-braiding form yields a faithful exact
linear braided tensor functor to finite-dimensional vector spaces. -/
theorem exists_braided_fiber_of_trivial_fusionForm
    (triv : letI := PointedBraiding.finiteUnits k C
            ∀ g, (PointedBraiding.fusionForm k C).q g = 1) :
    ∃ (F : C ⥤ FGModuleCat.{u} k) (_ : F.Additive) (_ : F.Braided) (_ : F.Linear k), IsTensorFunctor k F := by
  let := PointedBraiding.finiteUnits k C
  obtain ⟨G, group, finite, v, ⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence k C
  let := twistedBraiding v.property
  obtain ⟨e, he⟩ := PointedBraiding.fusionForm_of_presentation v E
  let M : AbelianThreeCocycle.FusionModel k := ⟨G,v⟩
  let D : PointedBraidedFusion k := { carrier := FGModuleCat.{u} k, fusion := FiniteVectorSpaces.pointedFusion k }
  let iso := (classificationOnModels (k := k)).app M
  have h (a : ((classification k).functor.obj M.category).G) : ((classification k).functor.obj M.category).form.q a = 1 :=
    (iso.hom.property a).trans ((he _).trans (triv _))
  obtain ⟨A⟩ := nonempty_arrow_of_trivial_form M.category D h
  let K := E.symm.equiv.functor ⋙ A.F
  let := A.braided
  let := A.additive
  let := A.linear
  let := E.symm.additive
  let : E.symm.equiv.functor.Linear k := E.symm.linear
  let : E.symm.equiv.functor.Braided := E.symm.braided
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : FusionCategory k (FGModuleCat.{u} k) := FusionCategory.ofExisting k _
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) X
  let : K.Additive := inferInstanceAs (E.symm.equiv.functor ⋙ A.F).Additive
  let : K.Braided := inferInstanceAs (E.symm.equiv.functor ⋙ A.F).Braided
  let : K.Linear k := inferInstanceAs ((E.symm.equiv.functor ⋙ A.F).Linear k)
  let : Limits.PreservesFiniteColimits K := (exact_of_all_projective K).2
  let : Simple (𝟙_ D.carrier) := @FusionCategory.simpleUnit k _ D.carrier _ _ _ _ _ _ D.fusion.toFusionCategory.toIsFusionCategory
  exact ⟨K,inferInstance,inferInstance,inferInstance,isTensorFunctor_of_rightExactMonoidal k K (Simple.not_isZero _)⟩

end CatLib
