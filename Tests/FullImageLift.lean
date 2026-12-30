/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:41:43 +08:00
-/
module

import CatLib.FusionCategory.BraidedRestriction
import CatLib.FusionCategory.Deligne.FactorRecognition
import CatLib.FusionCategory.FusionMultiplicity.VariableNumbering
import CatLib.FusionCategory.SubcategoryEquivalence.Restriction

/-! # Equivalences onto full images -/

namespace Tests.FullImageLift
open CategoryTheory

variable {A C : Type*} [Category* A] [Category* C]
    (P : ObjectProperty C) (F : A ⥤ C) (m : ∀ X, P (F.obj X))

/-- No closure under isomorphisms and no tensor structure are required. -/
example (ff : F.FullyFaithful) (h : P ≤ F.essImage) :
    (P.liftEquivalence F m ff h).functor ⋙ P.ι = F := rfl

example (h : (P.lift F m).EssSurj) (Y : C) (p : P Y) :
    F.essImage Y := (P.lift_essSurj_iff F m).mp h _ p

#print axioms CategoryTheory.ObjectProperty.lift_essImage_iff
#print axioms CategoryTheory.ObjectProperty.lift_isEquivalence_iff
#print axioms CatLib.FusionImage.tensorEquivalent
#print axioms CatLib.FusionImage.braidedEquivalent
#print axioms CatLib.LinearBraidedEmbedding.equivToImage
#print axioms CatLib.FusionImage.ribbon_factor
#print axioms CatLib.FusionMultiplicity.VariableSlots.categoryTable_numbering

end Tests.FullImageLift
