/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Dimension.SquaredNorm.Fusion
public import CatLib.TensorCategory.ModularityCriterion
public import CatLib.TensorCategory.PivotalTwistBalanced
public import CatLib.TensorCategory.PivotalTwistTrace
public import CatLib.TensorCategory.Semisimple.Spherical

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The dimension of a spherical fusion category in characteristic zero -/

open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalStructure C]

/-- The quantum trace of the pivotal isomorphism `X ≅ Xᘁᘁ` is the right trace of `𝟙 X`. -/
theorem quantumTrace_pivotalIso_hom (X : C) :
    quantumTraceToDoubleDual (ChosenPivotal.pivotalIso X).hom = ChosenPivotal.leftTrace (𝟙 X) := by
  simp only [quantumTraceToDoubleDual, ChosenPivotal.leftTrace_formula, leftQuantumTrace]
  rw [Category.id_comp]

end Trace

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [PivotalStructure C]

/-- The dimension of an object with respect to the twist of a braided pivotal category is its
right dimension. -/
theorem ribbonDim_pivotalTwist (X : C) :
    ribbonDim (pivotalTwist C pivotalIso pivotalIso_naturality) X =
      ChosenPivotal.leftTrace (𝟙 X) := by
  rw [ribbonDim, ribbonTrace, Category.id_comp, pivotalTwist_hom_app_comp_drinfeldMorphism]
  exact quantumTrace_pivotalIso_hom X

end Twist

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C]
  [AdmitsFusion k C]

end Fusion

end CatLib.TensorCategory

namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory

open CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalStructure C]
  [TraceSpherical C] [AdmitsFusion k C]

end CatLib.ChosenPivotal

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [PivotalStructure C] [TraceSpherical C] [AdmitsFusion k C]

end CatLib.TensorCategory
