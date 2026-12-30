/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:45:03 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryProjector

/-! # The support projector commutes with right tensoring -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib.FusionCenter
open scoped Classical
namespace CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimpleClasses
variable (S : ClosedSimpleClasses k C)

/-- Right tensoring by a supported object preserves both the supported and the
complementary simple summands. -/
theorem supportProjector_tensor_right {U : C} (hU : S.property U) (X : C) :
    (simpleSupportProjector k S.mem).app (X ⊗ U) = (simpleSupportProjector k S.mem).app X ▷ U :=
  (S.supportProjector_map_iff S (tensorRightAdjunction U (Uᘁ : C))).mpr
    ⟨fun _ h => ObjectProperty.prop_tensor h hU,
      fun _ h => ObjectProperty.prop_tensor h (S.rightDual_mem hU)⟩ X

end ClosedSimpleClasses
end CatLib
