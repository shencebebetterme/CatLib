/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.Maschke
public import CatLib.FusionCategory.Dimension.GlobalDimension
public import CatLib.FusionCategory.Dimension.IntrinsicNonzero

/-! # EGNO Theorem 9.3.2: the Drinfeld center of a fusion category is fusion -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

attribute [local instance] FusionCenter.centerRigid

/-- Nonvanishing of the intrinsic dimension suffices for semisimplicity
of the center, also in positive characteristic. -/
theorem fusionCategory_center_of_intrinsicDim_ne_zero (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type*) [Category* C] [FusionCategory k C] (h : TensorCategory.globalDim k C ≠ 0) :
    IsFusionCategory k (Center C) := by
  let := SimpleClass.fintype k C
  rw [FusionCategory.intrinsicDim_eq k C (FusionCenter.simpleDoubleDualIso k)] at h
  exact FusionCenter.fusion_of_dimension_ne_zero k (FusionCenter.simpleDoubleDualIso k) h

/-- EGNO Theorem 9.3.2. Over an algebraically closed field of characteristic
zero the Drinfeld center of every fusion category is fusion. -/
theorem fusionCategory_center (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] :
    IsFusionCategory k (Center C) := by
  let := FusionCategory.ofExisting k C
  exact fusionCategory_center_of_intrinsicDim_ne_zero k C (FusionCategory.intrinsicDim_ne_zero k C)

/-- The canonical fusion structure on the Drinfeld center in characteristic zero. -/
@[instance_reducible] def FusionCategory.center (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C] : FusionCategory k (Center C) := by
  letI := fusionCategory_center k C
  exact FusionCategory.ofExisting k (Center C)

end CatLib
