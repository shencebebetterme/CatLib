/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.CategoryTheory.TensorInverse.
-/
module
/-
Objects with a tensor inverse: exact pairings with invertible evaluation and coevaluation.
-/
public import Canon.Lemmas.CategoryTheory.TensorInverse

@[expose] public section
/-! # Tensor inverses in a monoidal category -/

namespace CategoryTheory

open MonoidalCategory

universe v u v₂ u₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section TensorInverse

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal functor carries a tensor inverse to a tensor inverse. -/
def Functor.Monoidal.mapTensorIsoUnit (F : C ⥤ D) [F.Monoidal] {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) :
    F.obj X ⊗ F.obj Y ≅ 𝟙_ D :=
  Functor.Monoidal.μIso F X Y ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm

end TensorInverse

section Skeleton

/-- The class of an object in the monoid of isomorphism classes of objects is a unit exactly
when the object has a two-sided tensor inverse up to isomorphism. -/
theorem isUnit_toSkeleton_iff (X : C) :
    IsUnit (toSkeleton X) ↔ ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) := by
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨b, h₁, h₂⟩
    obtain ⟨Y, rfl⟩ := Quotient.exists_rep b
    change toSkeleton X * toSkeleton Y = toSkeleton (𝟙_ C) at h₁
    change toSkeleton Y * toSkeleton X = toSkeleton (𝟙_ C) at h₂
    rw [← Skeleton.toSkeleton_tensorObj] at h₁ h₂
    exact ⟨Y, Quotient.exact h₁, Quotient.exact h₂⟩
  · rintro ⟨Y, h₁, h₂⟩
    refine ⟨toSkeleton Y, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj]
      exact Quotient.sound h₁
    · rw [← Skeleton.toSkeleton_tensorObj]
      exact Quotient.sound h₂

end Skeleton

end CategoryTheory
