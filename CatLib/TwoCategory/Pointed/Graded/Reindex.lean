/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:43:47 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Simple

/-! # Reindexing graded 2-vector spaces

An arbitrary map of grading sets induces a strict pullback. A bijection
induces a biequivalence. This realizes left and right translations,
conjugation and inversion on actual graded categories, functors and cells.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.GradedTwoVect
open CategoryTheory Bicategory
universe u v w
variable (k : Type u) [Field k] {G : Type w} {H : Type v}

/-- Pull back a grading along a map of sets. -/
def pullback (f : H → G) :
    StrictPseudofunctor (GradedTwoVect k G) (GradedTwoVect k H) :=
  StrictPseudofunctor.mk' {
    obj X := ⟨fun h => X.obj (f h)⟩
    map F h := F (f h)
    map₂ a h := a (f h)
    map₂_id := fun _ => rfl
    map₂_comp := fun _ _ => rfl
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_left_unitor := by
      intro _ _ F
      erw [eqToHom_refl]
      exact funext fun h => (Category.id_comp (λ_ (F (f h))).hom).symm
    map₂_right_unitor := by
      intro _ _ F
      erw [eqToHom_refl]
      exact funext fun h => (Category.id_comp (ρ_ (F (f h))).hom).symm
    map₂_associator := by
      intro _ _ _ _ F H K
      erw [eqToHom_refl]
      exact funext fun h => ((Category.id_comp
        ((α_ (F (f h)) (H (f h)) (K (f h))).hom ≫ 𝟙 _)).trans (Category.comp_id _)).symm }

/-- Relabel an object in the direction of a bijection. -/
def reindex {k : Type u} [Field k] (e : G ≃ H) (X : GradedTwoVect k G) :
    GradedTwoVect k H := (pullback k e.symm).obj X

/-- Relabelling is a biequivalence including all graded functors
and transformations. -/
def reindexEquivalence (e : G ≃ H) :
    Biequivalence (GradedTwoVect k G) (GradedTwoVect k H) where
  functor := (pullback k e.symm).toPseudofunctor
  isBiequivalence := {
    onHom X Y :=
      (Pi.equivalenceOfEquiv (fun g => X.obj g ⟶ Y.obj g) e.symm).symm.isEquivalence_functor
    onObjects Y := by
      refine ⟨reindex e.symm Y, ?_⟩
      change Nonempty (Bicategory.Equivalence (reindex e (reindex e.symm Y)) Y)
      have h : reindex e (reindex e.symm Y) = Y := by
        apply GradedTwoVect.ext
        change (fun g => Y.obj (e (e.symm g))) = Y.obj
        simp
      rw [h]
      exact ⟨Bicategory.Equivalence.id _⟩ }

@[simp] theorem reindex_delta (e : G ≃ H) (g : G) :
    reindex e (delta k g) = delta k (e g) := by
  classical
  apply GradedTwoVect.ext
  funext h
  change (delta k g).obj (e.symm h) = (delta k (e g)).obj h
  simp [delta, Equiv.symm_apply_eq]

variable {k}

@[simp] theorem rank_reindex (e : G ≃ H) (X : GradedTwoVect k G) (h : H) :
    rank (reindex e X) h = rank X (e.symm h) := rfl

variable [Group G]

/-- Conjugation on degrees is a genuine group action on the family of categories. -/
def conjugate (a : G) (X : GradedTwoVect k G) : GradedTwoVect k G :=
  reindex (MulAut.conj a).toEquiv X

@[simp] theorem conjugate_obj (a : G) (X : GradedTwoVect k G) (g : G) :
    (conjugate a X).obj g = X.obj (a⁻¹ * g * a) := rfl

@[simp] theorem conjugate_one (X : GradedTwoVect k G) : conjugate 1 X = X := by
  apply GradedTwoVect.ext
  funext g
  simp

theorem conjugate_mul (a b : G) (X : GradedTwoVect k G) :
    conjugate (a * b) X = conjugate a (conjugate b X) := by
  apply GradedTwoVect.ext
  funext g
  simp [mul_assoc]

@[simp] theorem conjugate_delta (a g : G) :
    conjugate a (delta k g) = delta k (a * g * a⁻¹) :=
  reindex_delta k (MulAut.conj a).toEquiv g

/-- Reverse the grading by inversion. This realizes the involution on
object classes. It does not specify triangle data for duals in a monoidal
bicategory. -/
def reverseGrades (X : GradedTwoVect k G) : GradedTwoVect k G :=
  reindex (Equiv.inv G) X

@[simp] theorem reverseGrades_obj (X : GradedTwoVect k G) (g : G) :
    (reverseGrades X).obj g = X.obj g⁻¹ := rfl

@[simp] theorem reverseGrades_reverseGrades (X : GradedTwoVect k G) :
    reverseGrades (reverseGrades X) = X := by
  apply GradedTwoVect.ext
  funext g
  simp

@[simp] theorem reverseGrades_delta (g : G) :
    reverseGrades (delta k g) = delta k g⁻¹ := reindex_delta k (Equiv.inv G) g

end CatLib.TwoCategory.GradedTwoVect
