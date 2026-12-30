/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:07:31 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SupportComparison
public import CatLib.FusionCategory.RightSupportProjector

/-! # The part of an object supported on a fusion subcategory

The largest supported subobject represents maps from supported objects.
Rigidity makes this construction commute with tensoring on either side by
an object of the subcategory. These projection formulas also apply to
subcategories without a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  (S : ClosedSimpleClasses k C)
local notation "ss" => fun X : C => IsMultifusionCategory.semisimple (k := k) X

/-- The maximal subobject with all simple constituents in the chosen subcategory. -/
def supportedPart (X : C) : SupportedPart S.property X :=
  SupportedPart.ofProjector (ss) S.mem X

/-- Right tensoring by a supported object preserves the universal supported subobject. -/
def supportedPartTensorRight {X U : C} (p : SupportedPart S.property X) (h : S.property U) :
    SupportedPart S.property (X ⊗ U) :=
  SupportedPart.mapPart (ss) (S := S.mem) p (ss) (T := S.mem) (tensorRight U)
    (S.supportProjector_tensor_right h)

/-- Left tensoring by a supported object preserves the universal supported subobject. -/
def supportedPartTensorLeft {X U : C} (p : SupportedPart S.property X) (h : S.property U) :
    SupportedPart S.property (U ⊗ X) :=
  SupportedPart.mapPart (ss) (S := S.mem) p (ss) (T := S.mem) (tensorLeft U)
    (S.supportProjector_tensor_left h)

end ClosedSimpleClasses
end CatLib
