/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:03:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
public import CatLib.TensorCategory.Pivotal.PartialTrace
public import Mathlib.LinearAlgebra.Trace
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # Mixed traces without a pivotal structure (EGNO 8.19)

The comparison with the double dual is natural but need not be monoidal.
The positive closure uses its forward component and the negative closure
uses its inverse. -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory Limits MonoidalCategory CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false


variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (ψ : 𝟭 C ≅ doubleDual C)

/-- The positive trace in (8.67). -/
def positiveTrace {X : C} (f : X ⟶ X) := quantumDimension k (f ≫ ψ.hom.app X)

/-- The negative trace in (8.67), expressed by the positive trace of the
dual map so that no independently chosen left dual is involved. -/
def negativeTrace {X : C} (f : X ⟶ X) := quantumDimension k ((ψ.inv.app X ≫ f)ᘁ)

theorem negativeTrace_eq {X : C} (f : X ⟶ X) : negativeTrace k ψ f =
    (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
      (End.of (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ (Xᘁ : C) ◁ (ψ.inv.app X ≫ f) ≫ ε_ X (Xᘁ : C))) := by
  unfold negativeTrace quantumDimension
  apply congrArg
  apply End.ext
  exact congrArg (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫ ·) (rightAdjointMate_comp_evaluation (ψ.inv.app X ≫ f))

/-- The scalar `d⁺(X)` of (8.68). -/
def rightDim (X : C) := quantumDimension k (ψ.hom.app X)

/-- The scalar `d⁻(X)` of (8.68). -/
def leftDim (X : C) := quantumDimension k ((ψ.inv.app X)ᘁ)

@[simp] theorem positiveTrace_id (X : C) : positiveTrace k ψ (𝟙 X) = rightDim k ψ X := by
  simp [positiveTrace, rightDim]
@[simp] theorem negativeTrace_id (X : C) : negativeTrace k ψ (𝟙 X) = leftDim k ψ X := by
  simp [negativeTrace, leftDim]

variable [IsAlgClosed k]

theorem rightDim_ne_zero (X : C) [Simple X] : rightDim k ψ X ≠ 0 :=
  fun h => simple_leftQuantumTrace_ne_zero k X (ψ.app X)
    ((map_eq_zero_iff _ (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective).mp h)

theorem leftDim_ne_zero (X : C) [Simple X] : leftDim k ψ X ≠ 0 := by
  let := simple_rightDual k X
  exact fun h => simple_leftQuantumTrace_ne_zero k (Xᘁ : C) (dualIso (ψ.app X)).symm
    ((map_eq_zero_iff _ (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective).mp h)

/-- The normalized nonspherical Hopf link of (8.69). -/
def normalizedS [BraidedCategory C] (X Y : C) : k :=
  negativeTrace k ψ (partialTraceRight (η_ Y (Yᘁ)) (bidualCap (ψ.app Y)) (doubleBraiding X Y).hom) / (leftDim k ψ X * rightDim k ψ Y)

/-- The automorphism of a fusion multiplicity space measuring the failure
of the chosen double-dual comparison to preserve tensor products. -/
def tensorDefect (Y Z : C) : Y ⊗ Z ≅ Y ⊗ Z :=
  (ψ.app Y ⊗ᵢ ψ.app Z) ≪≫ doubleDualTensor Y Z ≪≫ (ψ.app (Y ⊗ Z)).symm

/-- The normalized coefficients of (8.70). -/
def normalizedFusion (Y Z W : C) : k :=
  (rightDim k ψ W / (rightDim k ψ Y * rightDim k ψ Z)) *
    LinearMap.trace k _ (Linear.rightComp k W (tensorDefect k ψ Y Z).hom)

end CatLib.BraidedFusionTrace
