/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:18:48 +08:00
-/
module

public import CatLib.QuantumTopology.GaussSums
public import CatLib.QuantumTopology.FusionRules
public import CatLib.Modular.SplitCriterion
public import Canon.Lemmas.TensorCat.ModularRep
import Canon.TensorCat.ModularGroupRep.Proofs

/-! # Both modular matrix conventions on the actual simple labels

The unoriented Hopf-link matrix goes with inverse twists. Dualizing the
row index changes the corresponding diagonal to the positive twists.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory Matrix FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (r : RibbonStructure C) [Fintype (SimpleClass C)]

local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "t" => twistScalar k r
local notation "J" => TensorCat.SimpleClass C
local notation "R" => Matrix.reindexAlgEquiv k k (Equiv.symm (labels C))

section Matrices
variable [Fintype (TensorCat.SimpleClass C)] [DecidableEq (TensorCat.SimpleClass C)]

omit [IsAlgClosed k] in
theorem matrixS : R (TensorCat.sMatrix k r.θ) = S :=
  Matrix.ext fun i j => entry k r i j

theorem matrixDualS : R (TensorCat.dualSMatrix k r.θ) =
    Matrix.of fun i j : L => S (fusionDualClass k i) j := by
  let := isFusion k C
  ext i j
  change TensorCat.dualSMatrix k r.θ (labels C i) (labels C j) = S _ _
  rw [TensorCat.dualSMatrix_apply_eq_sMatrix, ← labelDual, entry]

theorem matrixT : R (TensorCat.tMatrix k r.θ) = diagonal (fun i : L => (t i)⁻¹) := by
  change (diagonal fun a : J => (TensorCat.twistScalar k r.θ a.out)⁻¹).submatrix (labels C) (labels C) = _
  rw [submatrix_diagonal_equiv]
  exact congrArg diagonal (funext fun i => congrArg Inv.inv (twist k r i))

theorem matrixTwist : R (TensorCat.twistMatrix k r.θ) = diagonal t := by
  change (diagonal fun a : J => TensorCat.twistScalar k r.θ a.out).submatrix (labels C) (labels C) = _
  rw [submatrix_diagonal_equiv]
  exact congrArg diagonal (funext (twist k r))

theorem twistOrder :
    orderOf (TensorCat.twistMatrix k r.θ) = orderOf (diagonal t) := by
  rw [← matrixTwist k r]
  exact (orderOf_injective (R).toMonoidHom (R).injective _).symm

end Matrices

/-- The two unnormalized relations over the ground field (R568). -/
theorem modularRelations (h : r.IsModular k) :
    (S * diagonal (fun i : L => (t i)⁻¹)) ^ 3 = negativeGaussSum k r • S ^ 2 ∧
      S ^ 4 = (∑ i : L, ribbonSimpleDimensionOver k r i ^ 2) ^ 2 • (1 : Matrix L L k) := by
  let := Fintype.ofEquiv _ (labels C)
  have m := TensorCat.modular_projective_representation_proved r.θ ((modularCriterion k r).mpr h)
  have c := congrArg R m.1
  have d := congrArg R m.2.1
  rw [map_pow, map_mul, map_smul, map_pow, matrixS, matrixT, gaussSum_neg_one] at c
  rw [map_pow, map_smul, map_one, matrixS, premodularDim] at d
  exact ⟨c,d⟩

/-- Positive twists give a second cubic identity with the other Gauss sum. -/
theorem dualModularRelation (h : r.IsModular k) :
    let U := Matrix.of fun i j : L => S (fusionDualClass k i) j
    (U * diagonal t) ^ 3 = positiveGaussSum k r • U ^ 2 := by
  let := Fintype.ofEquiv _ (labels C)
  have c := congrArg R (((modularCriterion k r).mpr h).dualSMatrix_mul_twistMatrix_pow_three k)
  rw [map_pow, map_mul, map_smul, map_pow, matrixDualS, matrixTwist, gaussSum_one] at c
  exact c

end CatLib.QuantumTopology
