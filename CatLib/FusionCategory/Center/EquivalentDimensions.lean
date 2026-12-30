/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:47:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.FusionCategory.Center.IntrinsicDimension
public import CatLib.FusionCategory.Center.MaschkeConverse
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Equivalence
public import CatLib.TensorCategory.Center.Dimension

/-! # Dimensions detected by the Drinfeld center

A linear tensor equivalence of Drinfeld centers forces equality of the base
FP dimensions. The center square formula and positivity suffice for this
direction, even if the equivalence carries no specified braiding. The
square of the intrinsic dimension is likewise invariant. Its vanishing
depends only on the equivalence class of the underlying center category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- Over possibly different fields an equivalence of the underlying categories
of finite tensor categories preserves the fusion property. -/
theorem FiniteTensorCategory.isFusion_iff_of_equivalence
    (k K : Type*) [Field k] [Field K] {C D : Type*}
    [Category* C] [Category* D] [FiniteTensorCategory k C] [FiniteTensorCategory K D]
    (e : C ≌ D) : IsFusionCategory k C ↔ IsFusionCategory K D := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨fun h => { semisimple := isFiniteSemisimple_of_equivalence e.symm h.semisimple },
    fun h => { semisimple := isFiniteSemisimple_of_equivalence e h.semisimple }⟩

namespace FusionCenter
attribute [local instance] centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*}
  [Category* C] [Category* D] [FusionCategory k C]

/-- Vanishing of the intrinsic dimension is detected by the underlying
category of the center alone. The equivalence need not be linear or monoidal. -/
theorem intrinsicDim_ne_zero_iff_of_centerEquivalence (K : Type*) [Field K] [IsAlgClosed K]
    [FusionCategory K D] (e : Center C ≌ Center D) :
    TensorCategory.globalDim k C ≠ 0 ↔ TensorCategory.globalDim K D ≠ 0 := by
  let := CentralEnd.finiteTensor k C
  let := CentralEnd.finiteTensor K D
  rw [← fusionCategory_center_iff, ← fusionCategory_center_iff]
  exact FiniteTensorCategory.isFusion_iff_of_equivalence k K e

variable [FusionCategory k D]

/-- Comparing squares requires no characteristic assumption. When either
center fails to be semisimple, both intrinsic dimensions are zero. -/
theorem intrinsicDim_sq_of_centerEquivalence (e : Center C ≌ Center D)
    [e.functor.Monoidal] [e.functor.Linear k] :
    TensorCategory.globalDim k C ^ 2 = TensorCategory.globalDim k D ^ 2 := by
  have h := intrinsicDim_ne_zero_iff_of_centerEquivalence k k e
  by_cases hc : TensorCategory.globalDim k C = 0
  · rw [hc,not_ne_iff.mp (mt h.mpr (not_not.mpr hc))]
  let := (fusionCategory_center_iff k C).mpr hc
  let := (fusionCategory_center_iff k D).mpr (h.mp hc)
  let := FusionCategory.ofExisting k (Center C)
  let := FusionCategory.ofExisting k (Center D)
  rw [← FusionCategory.intrinsicDim_center_of_isFusion, ← FusionCategory.intrinsicDim_center_of_isFusion]
  exact FusionCategory.intrinsicDim_equivalence (k := k) e

/-- A linear tensor equivalence `Z(C) ≌ Z(D)` determines `FPdim(C) = FPdim(D)`.
The two centers need not be semisimple. -/
theorem globalFPDim_of_center_equivalence (E : Center C ≌ Center D)
    [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear k] :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  have eq := CentralEnd.globalFPDim_of_center_equivalence k E
  rw [finiteTensorGlobalFPDim_eq_fusionGlobalFPDim,finiteTensorGlobalFPDim_eq_fusionGlobalFPDim] at eq
  exact eq

end FusionCenter
end CatLib
