/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:38:44 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
import CatLib.QuantumTopology.GlobalDimension
import CatLib.TensorCategory.DrinfeldCenterDim.Theorems

/-! # The intrinsic dimension of a fusion center (R510, EGNO 9.3.4)

The dimension identity uses fusion of the center only. Nonzero intrinsic
dimension implies this by the central Maschke argument. In characteristic
zero, R220 supplies nonvanishing without a choice of pivotal structure.
-/

public section
namespace CatLib
open CategoryTheory FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]

private theorem centerDim [P : Preadditive (CatLib.TensorCategory.DrinfeldCenter C)]
    [L : Linear k (CatLib.TensorCategory.DrinfeldCenter C)] [R : RightRigidCategory (CatLib.TensorCategory.DrinfeldCenter C)]
    (h : CatLib.TensorCategory.DrinfeldCenter.IsInherited k C) (hZ : CatLib.AdmitsFusion k (CatLib.TensorCategory.DrinfeldCenter C)) :
    CatLib.TensorCategory.globalDim k (CatLib.TensorCategory.DrinfeldCenter C) = CatLib.TensorCategory.globalDim k C ^ 2 := by
  obtain rfl : P = CatLib.TensorCategory.DrinfeldCenter.instPreadditive := h.preadditive_eq
  obtain rfl : L = CatLib.TensorCategory.DrinfeldCenter.instLinear k := h.linear_eq
  let := AdmitsFusion.ofExisting k C
  exact CatLib.TensorCategory.globalDim_drinfeldCenter_of_isFusion k C

/-- In any characteristic, a fusion center has dimension equal to the
square of the intrinsic dimension of its underlying fusion category. -/
theorem FusionCategory.intrinsicDim_center_of_isFusion [IsFusionCategory k (Center C)] :
    letI := FusionCategory.ofExisting k (Center C)
    intrinsicDim k (Center C) = intrinsicDim k C ^ 2 := by
  let := FusionCategory.ofExisting k (Center C)
  rw [← QuantumTopology.globalDim, ← QuantumTopology.globalDim]
  refine @centerDim k _ _ C _ _ (inferInstanceAs (Preadditive (Center C)))
    (inferInstanceAs (Linear k (Center C))) (centerRigid (C := C)).toRightRigidCategory
    ?_ ?_
  · exact ⟨fun f g => rfl, fun r f => rfl⟩
  · exact AdmitsFusion.ofExisting k (Center C)

theorem FusionCategory.intrinsicDim_center_of_ne_zero (h : intrinsicDim k C ≠ 0) :
    letI := fusionCategory_center_of_intrinsicDim_ne_zero k C h
    letI := FusionCategory.ofExisting k (Center C)
    intrinsicDim k (Center C) = intrinsicDim k C ^ 2 := by
  let := fusionCategory_center_of_intrinsicDim_ne_zero k C h
  exact intrinsicDim_center_of_isFusion k C

theorem FusionCategory.intrinsicDim_center [CharZero k] :
    letI := FusionCategory.center k C
    intrinsicDim k (Center C) = intrinsicDim k C ^ 2 := by
  let := fusionCategory_center k C
  exact intrinsicDim_center_of_isFusion k C

variable {k C}

/-- The square formula with arbitrary double-dual comparisons, also in
positive characteristic when the center is fusion. -/
theorem FusionCenter.center_dimension_square_of_isFusion [IsFusionCategory k (Center C)]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = (categoricalDimOfIso k s)^2 := by
  let := FusionCategory.ofExisting k (Center C)
  rw [← FusionCategory.intrinsicDim_eq k C s, ← FusionCategory.intrinsicDim_eq k (Center C) t]
  exact FusionCategory.intrinsicDim_center_of_isFusion k C

attribute [local instance] FusionCategory.center

/-- EGNO 9.3.4 evaluated using arbitrary comparisons with the double dual. -/
theorem FusionCenter.center_dimension_square [CharZero k]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = (categoricalDimOfIso k s)^2 := by
  let := fusionCategory_center k C
  exact center_dimension_square_of_isFusion s t

end CatLib
