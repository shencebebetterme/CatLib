/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:49:44 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.GlobalDimSpherical

/-! # Comparison of intrinsic global dimensions

We compare the two loops of each simple object before reindexing the
finite sum. No choice of pivotal structure enters this comparison.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

/-- The same double-dual comparison gives the same product of traces. -/
theorem squaredNormOf {X : C} [Simple X] (e : X ≅ (doubleDual C).obj X) :
    letI := AdmitsFusion.ofExisting k C
    CatLib.TensorCategory.squaredNormOf k e = squaredNormOfIso k e := by
  let := AdmitsFusion.ofExisting k C
  rw [CatLib.TensorCategory.squaredNormOf_eq, squaredNormOfIso,
    ← TensorCategory.endScalar_eq_unitEndEquiv, ← TensorCategory.endScalar_eq_unitEndEquiv]

variable [IsAlgClosed k]

theorem squaredNorm {X : C} [Simple X] (e : X ≅ (doubleDual C).obj X) :
    letI := AdmitsFusion.ofExisting k C
    CatLib.TensorCategory.squaredNorm k X = squaredNormOfIso k e := by
  let := AdmitsFusion.ofExisting k C
  exact (CatLib.TensorCategory.squaredNorm_eq_squaredNormOf k X e).trans (squaredNormOf k e)

/-- The global dimension in the extension theorem is the intrinsic
categorical dimension of the original fusion category. -/
theorem globalDim (C : Type*) [Category* C] [FusionCategory k C] :
    CatLib.TensorCategory.globalDim k C = FusionCategory.intrinsicDim k C := by
  let := AdmitsFusion.ofExisting k C
  let := SimpleClass.fintype k C
  rw [CatLib.TensorCategory.globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  unfold FusionCategory.intrinsicDim categoricalDimOfIso
  exact Finset.sum_congr rfl fun i _ => squaredNorm k (simpleDoubleDualIso k i)

end CatLib.QuantumTopology
