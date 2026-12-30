/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:34:55 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.CategoricalDimension
public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.TensorCategory.Equivalence.GlobalDimension

/-! # Pseudo-unitarity under finite equivariantization -/

@[expose] public section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The group order scales the intrinsic global dimension. This formulation
needs neither a pivotal structure nor choices of double-dual comparisons. -/
theorem globalDim (k : Type*) [Field k] [IsAlgClosed k]
    (G C : Type*) [Group G] [Fintype G] [Category* C] [FusionCategory k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] [NeZero (Fintype.card G : k)] :
    TensorCategory.globalDim k (EquivariantObject G C) =
      (Fintype.card G : k) * TensorCategory.globalDim k C := by
  rw [FusionCategory.intrinsicDim_eq k (EquivariantObject G C) (simpleDoubleDualIso k),
    FusionCategory.intrinsicDim_eq k C (simpleDoubleDualIso k)]
  exact globalCategoricalDim k G C _ _

/-- The two global dimensions are scaled by the same nonzero integer. -/
theorem pseudoUnitary_iff (G C : Type*) [Group G] [Fintype G] [Category* C]
    [FusionCategory ℂ C] [CategoricalGroupAction G C] [TensorGroupAction ℂ G C] :
    IsPseudoUnitary (EquivariantObject G C) ↔ IsPseudoUnitary C := by
  rw [isPseudoUnitary_iff_globalDim,isPseudoUnitary_iff_globalDim,globalDim,globalFPDim,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_right_inj' (NeZero.ne _)]

end CatLib.EquivariantObject
