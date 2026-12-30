/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:11:16 +08:00
-/
module

public import CatLib.CategoryTheory.CStarSubcategory
public import CatLib.CategoryTheory.Monoidal.ReverseFunctorLinear
public import CatLib.TensorCategory.Unitary.ReverseTensor
public import CatLib.FusionCategory.ReverseTensor

/-! # C*-norms and unitarity under tensor reversal -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C]

/-- Reversing the tensor product leaves all Banach spaces of maps intact. -/
@[instance_reducible] def CStarCategory.reverseTensor
    [Preadditive C] [Linear ℂ C] [CStarCategory C] : CStarCategory Cᴹᵒᵖ := by
  let := DaggerCategory.reverseTensor C
  exact CStarCategory.ofClosedHomImages (unmopFunctor C) (fun _ => rfl)
    (CStarCategory.closedHomImages_of_full _)

theorem CStarCategory.norm_reverseTensor [Preadditive C] [Linear ℂ C] [CStarCategory C]
    {X Y : Cᴹᵒᵖ} (f : X ⟶ Y) :
    letI := CStarCategory.reverseTensor C
    CStarCategory.norm f = CStarCategory.norm f.unmop := rfl

/-- Tensor reversal uses the original dagger and norm on maps. -/
@[instance_reducible] def UnitaryFusionCategory.reverseTensor [UFC C] : UFC Cᴹᵒᵖ :=
  { toFusionCategory := FusionCategory.reverseTensor (k := ℂ) (C := C)
    cstar := CStarCategory.reverseTensor C
    unitaryMonoidal := UnitaryMonoidalCategory.reverseTensor C }

end CatLib
