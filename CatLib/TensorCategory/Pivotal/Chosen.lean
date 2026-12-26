/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Linear.EndScalar
public import CatLib.TensorCategory.Pivotal.Structure

/-! # Calculations with a fixed pivotal structure

This module lets Lean infer a chosen `PivotalStructure` when a calculation
involves many objects of the same category. For comparison of two
structures the operations on the structure itself remain available.
The conventions for traces are those of EGNO §4.7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory

attribute [class] PivotalStructure

/-- Sphericity of the chosen pivot, expressed on all endomorphisms. -/
abbrev TraceSpherical (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [p : PivotalStructure C] := Fact p.IsTraceSpherical

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Underlying morphism of the quantum trace, without the endomorphism ring wrapper. -/
abbrev quantumTraceToDoubleDual {X : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C)) : 𝟙_ C ⟶ 𝟙_ C :=
  (leftQuantumTrace a).asHom

variable [p : PivotalStructure C]

namespace ChosenPivotal

/-- Component of the chosen natural isomorphism to the double dual. -/
abbrev pivotalIso (X : C) : X ≅ ((Xᘁ : C)ᘁ : C) := p.iso.app X

@[reassoc] theorem pivotalIso_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (pivotalIso Y).hom = (pivotalIso X).hom ≫ (fᘁ)ᘁ :=
  p.iso.hom.naturality f

@[reassoc] theorem pivotalIso_tensor (X Y : C) :
    (pivotalIso (X ⊗ Y)).hom ≫ (doubleDualTensor X Y).inv =
      (pivotalIso X).hom ⊗ₘ (pivotalIso Y).hom :=
  p.tensor_inv X Y

/-- Close the strand carrying the given endomorphism with the chosen pivot. -/
abbrev leftTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C := p.leftTrace f

/-- The opposite closure. -/
abbrev rightTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C := p.rightTrace f

theorem leftTrace_formula {X : C} (f : X ⟶ X) :
    leftTrace f = quantumTraceToDoubleDual (f ≫ (pivotalIso X).hom) := rfl

theorem rightTrace_formula {X : C} (f : X ⟶ X) :
    rightTrace f = inverseQuantumTrace ((pivotalIso X).inv ≫ f) :=
  p.rightTrace_eq_inverseQuantumTrace f

/-- The left dimension. -/
abbrev dim (X : C) : 𝟙_ C ⟶ 𝟙_ C := (p.dim X).asHom

/-- The right dimension, with no sphericity required. -/
abbrev rightDim (X : C) : 𝟙_ C ⟶ 𝟙_ C := rightTrace (𝟙 X)

theorem trace_eq [TraceSpherical C] {X : C} (f : X ⟶ X) :
    leftTrace f = rightTrace f :=
  (Fact.out : p.IsTraceSpherical) f

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- Right trace valued in the ground field when endomorphisms of the unit are scalars. -/
def scalarRightTrace {X : C} (f : X ⟶ X) : k := endScalar k (rightTrace f)

/-- Scalar right dimension. -/
def scalarRightDim (X : C) : k := endScalar k (rightDim X)

end ChosenPivotal
end CatLib
