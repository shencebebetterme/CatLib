/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:59:05 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryProjection

/-! # Functoriality of projection to a fusion subcategory

The projection is simultaneously left and right adjoint to the inclusion.
An adjoint pair that preserves the specified subcategories commutes
naturally with these projections.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (S : ClosedSimpleClasses k C) (T : ClosedSimpleClasses k D)

/-- Retain the summands in the subcategory. -/
def restrictToSupport : C ⥤ S.Category :=
  SupportedPart.coreflector S.supportedPart

def rightAdjunction : S.property.ι ⊣ S.restrictToSupport :=
  SupportedPart.adjunction S.supportedPart

def leftAdjunction : S.restrictToSupport ⊣ S.property.ι :=
  SupportedPart.leftAdjunction (fun X => IsMultifusionCategory.semisimple (k := k) X)
    (S := S.mem) S.supportedPart

variable {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
    (a : F ⊣ G) (l : ∀ X, S.property X → T.property (F.obj X))
    (r : ∀ Y, T.property Y → S.property (G.obj Y))

/-- The projection formula for an adjoint pair respecting the subcategories. -/
def projectionIso :
    SupportedPart.projection S.supportedPart ⋙ F ≅ F ⋙ SupportedPart.projection T.supportedPart :=
  SupportedPart.projectionIso
    (fun X => IsMultifusionCategory.semisimple (k := k) X)
    (fun Y => IsMultifusionCategory.semisimple (k := k) Y)
    (S := S.mem) (T := T.mem) F ((S.supportProjector_map_iff T a).mpr ⟨l,r⟩)
    S.supportedPart T.supportedPart

@[reassoc (attr := simp)]
theorem projectionIso_hom_ι (X : C) :
    (S.projectionIso T a l r).hom.app X ≫ (T.supportedPart (F.obj X)).ι =
      F.map (S.supportedPart X).ι :=
  SupportedPart.projectionIso_hom_app_ι (S := S.mem) (T := T.mem) _ _ F _ _ _ _

end CatLib.ClosedSimpleClasses
