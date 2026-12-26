/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:49:44 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.QuantumTopology.Fusion
public import Canon.Lemmas.TensorCat.GlobalDimSpherical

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
    letI := isFusion k C
    TensorCat.squaredNormOf k e = squaredNormOfIso k e := by
  let := isFusion k C
  rw [TensorCat.squaredNormOf_eq, squaredNormOfIso, ← endScalar, ← endScalar]
  rfl

variable [IsAlgClosed k]

theorem squaredNorm {X : C} [Simple X] (e : X ≅ (doubleDual C).obj X) :
    letI := isFusion k C
    TensorCat.squaredNorm k X = squaredNormOfIso k e := by
  let := isFusion k C
  exact (TensorCat.squaredNorm_eq_squaredNormOf k X e).trans (squaredNormOf k e)

/-- The global dimension in the extension theorem is the intrinsic
categorical dimension of the original fusion category. -/
theorem globalDim (C : Type*) [Category* C] [FusionCategory k C] :
    TensorCat.globalDim k C = FusionCategory.intrinsicDim k C := by
  let := isFusion k C
  let := SimpleClass.fintype k C
  let := Fintype.ofEquiv (SimpleClass C) (labels C)
  rw [TensorCat.globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  unfold FusionCategory.intrinsicDim categoricalDimOfIso
  refine (Fintype.sum_equiv (labels C) _ _ ?_).symm
  intro i
  exact ((TensorCat.squaredNorm_eq_of_iso k (labelIso C i)).trans
    (squaredNorm k (simpleDoubleDualIso k i))).symm

end CatLib.QuantumTopology
