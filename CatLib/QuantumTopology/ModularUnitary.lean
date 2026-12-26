/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:28:51 +08:00
-/
module
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.FusionCategory.Dimension.IntrinsicBasic

public import CatLib.QuantumTopology.ModularMatrices
public import Mathlib.LinearAlgebra.UnitaryGroup
import CatLib.TensorCategory.ModularUnitary.Theorems

/-! # Unitarity and algebraic entries with either normalization (R475) -/

public section
namespace CatLib.QuantumTopology
open CategoryTheory Matrix FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "I" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "T" => diagonal (twistScalar ℂ r)
local notation "U" => Matrix.of (fun i j : I => S (fusionDualClass ℂ i) j)

theorem modularUnitary (h : r.IsModular ℂ) {z : ℂ}
    (hz : z ^ 2 = ∑ i : I, ribbonSimpleDimensionOver ℂ r i ^ 2) :
    (z⁻¹ • S) * (z⁻¹ • S)ᴴ = 1 ∧
    (z⁻¹ • U) * (z⁻¹ • U)ᴴ = 1 ∧
    T * Tᴴ = 1 ∧
    ∀ i j : I, IsAlgebraic ℚ ((z⁻¹ • S) i j) ∧ IsAlgebraic ℚ (T i j) := by
  have hm := (modularCriterion ℂ r).mpr h
  have hd := hz.trans (r.intrinsicDim_eq_sum ℂ).symm
  obtain ⟨_, ⟨u,v⟩, a⟩ := CatLib.TensorCategory.sMatrix_tMatrix_unitary_proved r.θ hm z hd
  have hd' := hz.trans (premodularDim ℂ r).symm
  rw [TensorCategory.IsPremodular.premodularDim_eq_sum ℂ hm.1] at hd'
  have w := Matrix.mem_unitaryGroup_iff.mp (hm.inv_smul_sMatrix_mem_unitaryGroup hd')
  simp only [matrixS, matrixDualS, matrixTwist] at u v w
  refine ⟨w,u,v, fun i j => ?_⟩
  have x := (a (fusionDualClass ℂ i) j).1
  have y := (a i j).2
  rw [matrixDualS, Matrix.smul_apply, Matrix.of_apply, fusionDualClass_involutive] at x
  rw [matrixTwist] at y
  exact ⟨x,y⟩

end CatLib.QuantumTopology
