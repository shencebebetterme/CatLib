/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Spherical
public import CatLib.TensorCategory.Center.Semisimple.Semisimple
public import CatLib.Modular.Simple
public import CatLib.TensorCategory.Rigidity.DualBases

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Dimensions in spherical fusion categories -/

open CategoryTheory MonoidalCategory Limits Module

namespace CatLib.FusionCategory

universe w v u

section Splitting

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalStructure C]
  [HasScalarEnd k (𝟙_ C)]

theorem endScalar_catTrace_sum {α : Type*} (t : Finset α) {X : C} (f : α → (X ⟶ X)) :
    endScalar k (ChosenPivotal.leftTrace (∑ a ∈ t, f a)) = ∑ a ∈ t, endScalar k (ChosenPivotal.leftTrace (f a)) :=
  (congrArg (endScalar k) (catTrace_sum t f)).trans (endScalar_sum t _)

end Splitting

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalStructure C] [IsFusionCategory k C]

variable [TraceSpherical C]

omit [IsAlgClosed k] in
theorem rightCatTrace_id_eq_qdim (X : C) : ChosenPivotal.rightTrace (𝟙 X) = qdim k X • 𝟙 (𝟙_ C) := by
  rw [← ChosenPivotal.trace_eq, catTrace_id, qdim, HasScalarEnd.smul_id]

end CatLib.FusionCategory
