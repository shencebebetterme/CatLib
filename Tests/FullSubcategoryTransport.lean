/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:25:09 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.FullSubcategoryEquivalence
import CatLib.TensorCategory.SubcategoryLift

/-! # Structure on the equivalence between full subcategories -/

open CategoryTheory
noncomputable section
variable {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) (P : ObjectProperty C) (Q : ObjectProperty D)
    [Q.IsClosedUnderIsomorphisms] (h : Q.inverseImage e.functor = P)

-- No closedness of the source property is needed.
example [Preadditive C] [Preadditive D] [e.functor.Additive] :
    (e.congrFullSubcategory h).functor.Additive := inferInstance

-- The scalar need only form a semiring.
example (R : Type*) [Semiring R] [Preadditive C] [Preadditive D] [Linear R C] [Linear R D]
    [e.functor.Linear R] : (e.congrFullSubcategory h).functor.Linear R := inferInstance

variable [MonoidalCategory C] [MonoidalCategory D] [P.IsMonoidal] [Q.IsMonoidal]

example [e.functor.Monoidal] :
    (e.congrFullSubcategoryIso h).hom.IsMonoidal := inferInstance

example [BraidedCategory C] [BraidedCategory D] [e.functor.Braided] :
    (e.congrFullSubcategory h).functor.Braided := inferInstance

#print axioms ObjectProperty.lift_linear
#print axioms ObjectProperty.liftCompιIso_monoidal
#print axioms Equivalence.congrFullSubcategory_additive
#print axioms Equivalence.congrFullSubcategory_linear
#print axioms Equivalence.congrFullSubcategory_monoidal
#print axioms Equivalence.congrFullSubcategory_braided
#print axioms Equivalence.congrFullSubcategoryIso_monoidal
#print axioms CatLib.TensorCategory.SubcategoryLift.isTensorEquivalent
