/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:18:48 +08:00
-/
module

public import CatLib.QuantumTopology.GaussSums
public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.UnitScalar
public import CatLib.Modular.SplitCriterion
public import CatLib.Modular.Representation.Calculations
import CatLib.Modular.Representation.Group.Theorems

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

theorem matrixDualS : TensorCategory.dualSMatrix k r.θ =
    Matrix.of fun i j : L => S (fusionDualClass k i) j := by
  let := AdmitsFusion.ofExisting k C
  ext i j
  rw [TensorCategory.dualSMatrix_apply_eq_sMatrix, SimpleClass.dual_eq_fusionDualClass, entry]
  rfl

theorem matrixT : TensorCategory.tMatrix k r.θ = diagonal (fun i : L => (t i)⁻¹) :=
  congrArg diagonal (funext fun i => congrArg Inv.inv (twist k r i))

theorem matrixTwist : TensorCategory.twistMatrix k r.θ = diagonal t :=
  congrArg diagonal (funext (twist k r))

theorem twistOrder : orderOf (TensorCategory.twistMatrix k r.θ) = orderOf (diagonal t) :=
  congrArg orderOf (matrixTwist k r)

/-- The two unnormalized relations over the ground field (R568). -/
theorem modularRelations (h : r.IsModular k) :
    (S * diagonal (fun i : L => (t i)⁻¹)) ^ 3 = negativeGaussSum k r • S ^ 2 ∧
      S ^ 4 = (∑ i : L, ribbonSimpleDimensionOver k r i ^ 2) ^ 2 • (1 : Matrix L L k) := by
  have m := CatLib.TensorCategory.modular_projective_representation_proved r.θ ((modularCriterion k r).mpr h)
  exact ⟨by simpa only [matrixS, matrixT, gaussSum_neg_one] using m.1,
    by simpa only [matrixS, premodularDim] using m.2.1⟩

/-- Positive twists give a second cubic identity with the other Gauss sum. -/
theorem dualModularRelation (h : r.IsModular k) :
    let U := Matrix.of fun i j : L => S (fusionDualClass k i) j
    (U * diagonal t) ^ 3 = positiveGaussSum k r • U ^ 2 := by
  simpa only [matrixDualS, matrixTwist, gaussSum_one] using
    ((modularCriterion k r).mpr h).dualSMatrix_mul_twistMatrix_pow_three k

end CatLib.QuantumTopology
