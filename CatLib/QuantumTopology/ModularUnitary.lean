/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:28:51 +08:00
-/
module

public import CatLib.QuantumTopology.ModularMatrices
public import CatLib.QuantumTopology.GlobalDimension
public import Mathlib.LinearAlgebra.UnitaryGroup
import Canon.TensorCat.ModularUnitary.Proofs

/-! # Unitarity and algebraic entries with either normalization (R475) -/

public section
namespace CatLib.QuantumTopology
open CategoryTheory Matrix FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem reindexUnitary {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) {M : Matrix I I ℂ} (h : M * Mᴴ = 1) :
    let N := reindexAlgEquiv ℂ ℂ e M
    N * Nᴴ = 1 := by
  have w := congrArg (reindexAlgEquiv ℂ ℂ e) h
  rw [map_mul, map_one] at w
  exact w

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
  let := Fintype.ofEquiv _ (labels C)
  have hm := (modularCriterion ℂ r).mpr h
  have hd := hz.trans ((globalDim ℂ C).trans (r.intrinsicDim_eq_sum ℂ)).symm
  obtain ⟨_, ⟨u,v⟩, a⟩ := TensorCat.sMatrix_tMatrix_unitary_proved r.θ hm z hd
  have u' := reindexUnitary (labels C).symm u
  have v' := reindexUnitary (labels C).symm v
  have hd' := hz.trans (premodularDim ℂ r).symm
  rw [TensorCat.IsPremodular.premodularDim_eq_sum ℂ hm.1] at hd'
  have w := reindexUnitary (labels C).symm
    (Matrix.mem_unitaryGroup_iff.mp (hm.inv_smul_sMatrix_mem_unitaryGroup hd'))
  simp only [map_smul, matrixS, matrixDualS, matrixTwist] at u' v' w
  refine ⟨w,u',v', fun i j => ?_⟩
  let R := reindexAlgEquiv ℂ ℂ (labels C).symm
  have x : IsAlgebraic ℚ (R (z⁻¹ • TensorCat.dualSMatrix ℂ r.θ) (fusionDualClass ℂ i) j) :=
    (a (labels C (fusionDualClass ℂ i)) (labels C j)).1
  have y : IsAlgebraic ℚ (R (TensorCat.twistMatrix ℂ r.θ) i j) :=
    (a (labels C i) (labels C j)).2
  dsimp only [R] at x y
  rw [map_smul, matrixDualS, Matrix.smul_apply, Matrix.of_apply, fusionDualClass_involutive] at x
  rw [matrixTwist] at y
  exact ⟨x,y⟩

end CatLib.QuantumTopology
