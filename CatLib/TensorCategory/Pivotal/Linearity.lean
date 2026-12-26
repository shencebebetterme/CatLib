/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.Pivotal.Chosen
public import CatLib.TensorCategory.Pivotal.Trace
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # Cyclicity and linearity of pivotal traces

Left cyclicity is the cyclicity of the pivotal endomorphism trace.
Passing to mates reverses composition and gives right cyclicity.
-/

@[expose] public section
namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [p : PivotalStructure C]

theorem leftTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    leftTrace (f ≫ g) = leftTrace (g ≫ f) :=
  pivotalEndTrace_cyclic p f g

theorem rightTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    rightTrace (f ≫ g) = rightTrace (g ≫ f) := by
  rw [rightTrace, rightTrace, p.rightTrace_eq_leftTrace_mate,
    p.rightTrace_eq_leftTrace_mate, comp_rightAdjointMate, comp_rightAdjointMate]
  exact pivotalEndTrace_cyclic p _ _

variable [Preadditive C] [MonoidalPreadditive C]

@[simp] theorem leftTrace_zero (X : C) : leftTrace (0 : X ⟶ X) = 0 := by
  simp [leftTrace_formula, quantumTraceToDoubleDual, leftQuantumTrace]

@[simp] theorem leftTrace_add {X : C} (f g : X ⟶ X) :
    leftTrace (f + g) = leftTrace f + leftTrace g := by
  simp [leftTrace_formula, quantumTraceToDoubleDual, leftQuantumTrace]

@[simp] theorem leftTrace_neg {X : C} (f : X ⟶ X) : leftTrace (-f) = -leftTrace f :=
  eq_neg_of_add_eq_zero_left (by rw [← leftTrace_add, neg_add_cancel, leftTrace_zero])

theorem leftTrace_sub {X : C} (f g : X ⟶ X) :
    leftTrace (f - g) = leftTrace f - leftTrace g := by
  rw [sub_eq_add_neg, leftTrace_add, leftTrace_neg, sub_eq_add_neg]

@[simp] theorem leftTrace_smul {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
    (c : k) {X : C} (f : X ⟶ X) : leftTrace (c • f) = c • leftTrace f := by
  simp [leftTrace_formula, quantumTraceToDoubleDual, leftQuantumTrace]

@[simp] theorem rightTrace_zero (X : C) : rightTrace (0 : X ⟶ X) = 0 := by
  simp [rightTrace_formula, inverseQuantumTrace]

@[simp] theorem rightTrace_add {X : C} (f g : X ⟶ X) :
    rightTrace (f + g) = rightTrace f + rightTrace g := by
  simp [rightTrace_formula, inverseQuantumTrace]

@[simp] theorem rightTrace_neg {X : C} (f : X ⟶ X) : rightTrace (-f) = -rightTrace f :=
  eq_neg_of_add_eq_zero_left (by rw [← rightTrace_add, neg_add_cancel, rightTrace_zero])

theorem rightTrace_sub {X : C} (f g : X ⟶ X) :
    rightTrace (f - g) = rightTrace f - rightTrace g := by
  rw [sub_eq_add_neg, rightTrace_add, rightTrace_neg, sub_eq_add_neg]

@[simp] theorem rightTrace_smul {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
    (c : k) {X : C} (f : X ⟶ X) : rightTrace (c • f) = c • rightTrace f := by
  simp [rightTrace_formula, inverseQuantumTrace]

end CatLib.ChosenPivotal
