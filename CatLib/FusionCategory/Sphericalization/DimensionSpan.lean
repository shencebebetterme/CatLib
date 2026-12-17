/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:39:44 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.DimensionField
public import Mathlib.Algebra.Algebra.Operations

/-! # The signed dimensions linearly span their field -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory IntermediateField
open scoped Pointwise
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The rational span of the simple signed dimensions is already a field:
the fusion rules close it under products and its dimension is finite. -/
theorem signedDimensionField_span (sd : SelfDualSimples C) :
    (signedDimensionField sd).toSubalgebra.toSubmodule = Submodule.span ℚ (Set.range (positiveLiftDimension sd)) := by
  let a := positiveLiftDimension sd
  let V := Submodule.span ℚ (Set.range a)
  have one : (1:ℂ) ∈ V := Submodule.subset_span ⟨_,positiveLiftDimension_unit sd⟩
  have mul : V*V ≤ V := by
    rw [show V = Submodule.span ℚ (Set.range a) from rfl,Submodule.span_mul_span,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change a i * a j ∈ V
    rw [show a i * a j = _ from positiveLiftDimension_mul sd i j]
    apply V.sum_mem
    intro l _
    have mem : a l ∈ V := Submodule.subset_span ⟨l,rfl⟩
    simpa [Algebra.smul_def,a] using V.smul_mem ((signedCoefficient sd i j l:ℤ):ℚ) mem
  let A : Subalgebra ℚ ℂ := {
    carrier := V
    add_mem' := V.add_mem
    zero_mem' := V.zero_mem
    one_mem' := one
    mul_mem' := fun hx hy => mul (Submodule.mul_mem_mul hx hy)
    algebraMap_mem' := fun r => by simpa [Algebra.smul_def] using V.smul_mem r one }
  let : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range a)
  let : FiniteDimensional ℚ A := inferInstanceAs (FiniteDimensional ℚ V)
  let K := Algebra.IsAlgebraic.toIntermediateField A
  have eq : signedDimensionField sd = K := by
    apply le_antisymm
    · exact adjoin_le_iff.mpr fun _ hx => Submodule.subset_span hx
    · change V ≤ (signedDimensionField sd).toSubalgebra.toSubmodule
      exact Submodule.span_le.mpr (subset_adjoin ℚ _)
  rw [eq]
  rfl

end CatLib.SelfDualSphericalization
