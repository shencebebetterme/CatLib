/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.TensorCategory.GlobalDim
public import CatLib.TensorCategory.Pivotal.Spherical.Families
public import CatLib.TensorCategory.QuantumTrace.Scalar

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The squared norm does not depend on the choices
-/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- Any isomorphism with the double dual computes the squared norm. -/
theorem squaredNorm_eq [IsAlgClosed k] (X : C) [Simple X] (a : X ≅ (Xᘁ)ᘁ) :
    squaredNorm k X = squaredNormOfIso k a := by
  let := AdmitsFusion.ofExisting k C
  exact TensorCategory.squaredNorm_eq_squaredNormOf k X a

/-- Squared norm is constant on isomorphism classes. -/
theorem squaredNorm_congr [IsAlgClosed k] {X Y : C} [Simple X] [Simple Y] (e : X ≅ Y) :
    squaredNorm k X = squaredNorm k Y := by
  let := AdmitsFusion.ofExisting k C
  exact TensorCategory.squaredNorm_eq_of_iso k e

/-- The squared norm of the unit is one. -/
theorem squaredNorm_unit [IsAlgClosed k] [Simple (𝟙_ C)] : squaredNorm k (𝟙_ C) = 1 := by
  let := RightRigidCategory.rightDual (𝟙_ C)
  refine (squaredNorm_eq k (𝟙_ C) (FusionCenter.doubleDualUnit (C := C))).trans ?_
  change endScalar k (leftQuantumTrace (FusionCenter.doubleDualUnit (C := C)).hom).asHom *
    endScalar k (inverseQuantumTrace (FusionCenter.doubleDualUnit (C := C)).inv) = 1
  rw [FusionCenter.leftQuantumTrace_doubleDualUnit, inverseQuantumTrace_doubleDualUnit, End.one_asHom,
    HasScalarEnd.map_id,
    one_mul]

end CatLib.FusionCategory
