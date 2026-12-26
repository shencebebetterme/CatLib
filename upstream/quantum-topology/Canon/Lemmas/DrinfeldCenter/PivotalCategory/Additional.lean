/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.DrinfeldCenter.PivotalCategory.
-/
module
public import Canon.Lemmas.DrinfeldCenter.PivotalCategory
public import Canon.Lemmas.TensorCat.PivotalTwistBalanced.Additional
public import Canon.TensorCat.TwistPivotal

@[expose] public section
/-! # Traces and dimensions of the Drinfeld centre of a pivotal category -/

noncomputable section

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- The forgetful functor sends the pivotal isomorphism of an object of the centre to the
pivotal isomorphism of its underlying object. -/
theorem forget_map_pivotalIso_hom (X : DrinfeldCenter C) :
    (forget C).map (PivotalCategoryB.pivotalIso X).hom =
      (PivotalCategoryB.pivotalIso ((forget C).obj X)).hom :=
  rfl

/-- The forgetful functor sends the inverse pivotal isomorphism of an object of the centre to
the inverse pivotal isomorphism of its underlying object. -/
theorem forget_map_pivotalIso_inv (X : DrinfeldCenter C) :
    (forget C).map (PivotalCategoryB.pivotalIso X).inv =
      (PivotalCategoryB.pivotalIso ((forget C).obj X)).inv :=
  rfl

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The scalar trace of an endomorphism of the centre is the scalar trace of the underlying
endomorphism. -/
theorem scalarTrace_eq_forget {X : DrinfeldCenter C} (f : X ⟶ X) :
    PivotalCategoryB.scalarTrace k f = PivotalCategoryB.scalarTrace k ((forget C).map f) := by
  rw [PivotalCategoryB.scalarTrace, ← endScalar_forget_map, forget_map_leftTrace]
  rfl

end Linear

end DrinfeldCenter

end TensorCat
