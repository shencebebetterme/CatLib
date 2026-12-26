/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.PivotalTwistBalanced
public import Canon.TensorCat.DrinfeldCenter.InducedPivotal

@[expose] public section
/-! # Traces and dimensions of the Drinfeld centre of a pivotal category -/

noncomputable section

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- The forgetful functor sends the left trace of an endomorphism of the centre to the left
trace of the underlying endomorphism. -/
theorem forget_map_leftTrace {X : DrinfeldCenter C} (f : X ⟶ X) :
    (forget C).map (PivotalCategoryB.leftTrace f) = PivotalCategoryB.leftTrace ((forget C).map f) := by
  simp only [PivotalCategoryB.leftTrace, Functor.map_comp, forget_map_whiskerLeft]
  rfl

/-- The forgetful functor sends the right trace of an endomorphism of the centre to the right
trace of the underlying endomorphism. -/
theorem forget_map_rightTrace {X : DrinfeldCenter C} (f : X ⟶ X) :
    (forget C).map (PivotalCategoryB.rightTrace f) =
      PivotalCategoryB.rightTrace ((forget C).map f) := by
  simp only [PivotalCategoryB.rightTrace, Functor.map_comp, forget_map_whiskerRight]
  rfl

/-- The forgetful functor sends the dimension of an object of the centre to the dimension of
its underlying object. -/
theorem forget_map_dim (X : DrinfeldCenter C) :
    (forget C).map (PivotalCategoryB.dim X) = PivotalCategoryB.dim ((forget C).obj X) := by
  rw [PivotalCategoryB.dim, forget_map_leftTrace, CategoryTheory.Functor.map_id]
  rfl

/-- The Drinfeld centre of a spherical category is spherical. -/
instance instIsSpherical [IsSpherical C] : IsSpherical (DrinfeldCenter C) where
  leftTrace_eq_rightTrace f :=
    hom_ext (by
      rw [forget_map_leftTrace, forget_map_rightTrace]
      exact IsSpherical.leftTrace_eq_rightTrace ((forget C).map f))

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [RigidCategory C] [PivotalCategoryB C] in
/-- The scalar of an endomorphism of an object of the centre is the scalar of the underlying
endomorphism. -/
theorem endScalar_forget_map {X : DrinfeldCenter C} (f : X ⟶ X) :
    endScalar k ((forget C).map f) = endScalar k f := by
  have key : ∀ a : k, a • 𝟙 ((forget C).obj X) = (forget C).map f ↔ a • 𝟙 X = f := fun a => by
    rw [← CategoryTheory.Functor.map_id, ← forget_map_smul]
    exact ⟨fun h => (forget C).map_injective h, fun h => congrArg _ h⟩
  have hiff : (∃! a : k, a • 𝟙 ((forget C).obj X) = (forget C).map f) ↔ ∃! a : k, a • 𝟙 X = f :=
    existsUnique_congr key
  unfold endScalar
  by_cases h : ∃! a : k, a • 𝟙 X = f
  · rw [dite_eq_left h, dite_eq_left (hiff.2 h)]
    exact h.unique ((key _).1 (hiff.2 h).choose_spec.1) h.choose_spec.1
  · rw [dite_eq_right h, dite_eq_right fun h' => h (hiff.1 h')]

/-- The scalar dimension of an object of the centre is the scalar dimension of its underlying
object. -/
theorem scalarDim_eq_forget (X : DrinfeldCenter C) :
    PivotalCategoryB.scalarDim k X = PivotalCategoryB.scalarDim k ((forget C).obj X) := by
  rw [PivotalCategoryB.scalarDim, ← endScalar_forget_map, forget_map_dim]
  rfl

end Linear

end DrinfeldCenter

end TensorCat
