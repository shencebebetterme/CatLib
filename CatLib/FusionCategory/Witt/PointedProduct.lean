/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:52:12 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PropertyS
public import CatLib.FusionCategory.Witt.AnisotropicProduct
import CatLib.FusionCategory.Dimension.TensorFunctor
import CatLib.FusionCategory.Grading.TambaraYamagamiClassification

/-! # Adjoining an anisotropic pointed factor

An anisotropic category with trivial group of invertibles remains
anisotropic after taking its product with an anisotropic pointed category.
Their central images cannot share a nonunit simple.
-/

@[expose] public section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}
  (p : Product X Y Z)
include p

theorem right_dimension {d : ℝ}
    (h : d * fusionGlobalFPDim (C:=X.C) k = fusionGlobalFPDim (C:=Z.C) k) :
    fusionGlobalFPDim (C:=Y.C) k = d := by
  apply mul_left_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k X.C)))
  rw [p.globalFPDim,← h,mul_comm]

theorem anisotropic_of_pointed
    (a : IsCompletelyAnisotropic k X.C) (b : IsCompletelyAnisotropic k Y.C)
    (trivial : ∀ V : X.C, Simple V → IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (pt : IsPointedTensorCategory (C:=Y.C)) : IsCompletelyAnisotropic k Z.C := by
  apply p.anisotropic_of_disjoint a b
  intro B c t F brF addF linF G brG addG linG ff gg comm V W s u e
  have eq := fusionFPDim_eq_of_common_image k (F ⋙ Center.forget B) (G ⋙ Center.forget B)
    (X:=V) (Y:=W) e
  apply trivial V s
  rw [simple_invertible_iff_fpDim_sq_one k V,eq,← simple_invertible_iff_fpDim_sq_one k W]
  exact pt W u

theorem anisotropic_of_propertyS_pointed (s : X.PropertyS)
    (b : IsCompletelyAnisotropic k Y.C) (pt : IsPointedTensorCategory (C:=Y.C)) :
    IsCompletelyAnisotropic k Z.C :=
  p.anisotropic_of_pointed s.anisotropic b (fun _ _ => s.invertible_unit) pt

end CatLib.Witt.Product
