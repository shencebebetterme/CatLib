/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.PivotalTwistBalanced
public import CatLib.TensorCategory.Center.Fusion.InducedPivotal

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
/-! # Traces and dimensions of the Drinfeld centre of a pivotal category -/

noncomputable section

namespace CatLib.TensorCategory

namespace Center
open CategoryTheory.Center

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalStructure C]

/-- The forgetful functor sends the left trace of an endomorphism of the centre to the left
trace of the underlying endomorphism. -/
theorem forget_map_leftTrace {X : Center C} (f : X ⟶ X) :
    (Center.forget C).map (ChosenPivotal.rightTrace f) = ChosenPivotal.rightTrace ((Center.forget C).map f) := by
  simp only [ChosenPivotal.rightTrace_formula, inverseQuantumTrace, Functor.map_comp, forget_map_whiskerLeft]
  rfl

/-- The forgetful functor sends the right trace of an endomorphism of the centre to the right
trace of the underlying endomorphism. -/
theorem forget_map_rightTrace {X : Center C} (f : X ⟶ X) :
    (Center.forget C).map (ChosenPivotal.leftTrace f) =
      ChosenPivotal.leftTrace ((Center.forget C).map f) := by
  simp only [ChosenPivotal.leftTrace_formula, quantumTraceToDoubleDual, leftQuantumTrace, Functor.map_comp, forget_map_whiskerRight]
  rfl

/-- The forgetful functor sends the dimension of an object of the centre to the dimension of
its underlying object. -/
theorem forget_map_dim (X : Center C) :
    (Center.forget C).map (ChosenPivotal.rightDim X) = ChosenPivotal.rightDim ((Center.forget C).obj X) := by
  rw [ChosenPivotal.rightDim, forget_map_leftTrace, CategoryTheory.Functor.map_id]

/-- The Drinfeld centre of a spherical category is spherical. -/
instance instIsSpherical [TraceSpherical C] : TraceSpherical (Center C) where
  out {_} f := by
    change ChosenPivotal.leftTrace f = ChosenPivotal.rightTrace f
    symm
    exact (Center.forget _).map_injective (by
        rw [forget_map_leftTrace, forget_map_rightTrace]
        exact (ChosenPivotal.trace_eq ((Center.forget C).map f)).symm)

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [RigidCategory C] [PivotalStructure C] in
/-- The scalar of an endomorphism of an object of the centre is the scalar of the underlying
endomorphism. -/
theorem endScalar_forget_map {X : Center C} (f : X ⟶ X) :
    endScalar k ((Center.forget C).map f) = endScalar k f := by
  have key : ∀ a : k, a • 𝟙 ((Center.forget C).obj X) = (Center.forget C).map f ↔ a • 𝟙 X = f := fun a => by
    rw [← CategoryTheory.Functor.map_id, ← forget_map_smul]
    exact ⟨fun h => (Center.forget C).map_injective h, fun h => congrArg _ h⟩
  have hiff : (∃! a : k, a • 𝟙 ((Center.forget C).obj X) = (Center.forget C).map f) ↔ ∃! a : k, a • 𝟙 X = f :=
    existsUnique_congr key
  unfold endScalar
  by_cases h : ∃! a : k, a • 𝟙 X = f
  · rw [dite_eq_left h, dite_eq_left (hiff.2 h)]
    exact h.unique ((key _).1 (hiff.2 h).choose_spec.1) h.choose_spec.1
  · rw [dite_eq_right h, dite_eq_right fun h' => h (hiff.1 h')]

/-- The scalar dimension of an object of the centre is the scalar dimension of its underlying
object. -/
theorem scalarDim_eq_forget (X : Center C) :
    ChosenPivotal.scalarRightDim k X = ChosenPivotal.scalarRightDim k ((Center.forget C).obj X) := by
  rw [ChosenPivotal.scalarRightDim, ← endScalar_forget_map, forget_map_dim]
  rfl

end Linear

end Center

end CatLib.TensorCategory
