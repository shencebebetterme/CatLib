/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties

@[expose] public section
/-! # Centralizers as braided monoidal subcategories -/

universe v u

namespace CatLib

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

instance centralizer_isClosedUnderIsomorphisms (P : ObjectProperty C) :
    (braidedCentralizer P).IsClosedUnderIsomorphisms where
  of_iso e h := centralizer_of_iso e h

instance centralizer_isStableUnderRetracts (P : ObjectProperty C) :
    (braidedCentralizer P).IsStableUnderRetracts where
  of_retract r h := centralizer_of_retract r h

/-- The centralizer of a class of objects of a right rigid braided category is right rigid:
the right dual of an object of the centralizer lies in the centralizer, with the evaluation
and the coevaluation of the ambient category. -/
instance centralizer_rightRigidCategory [RightRigidCategory C] (P : ObjectProperty C) :
    RightRigidCategory (braidedCentralizer P).FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, centralizer_of_exactPairing X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ X.obj X.objᘁ)
          evaluation' := ObjectProperty.homMk (ε_ X.obj X.objᘁ)
          coevaluation_evaluation' := ObjectProperty.hom_ext _
            (ExactPairing.coevaluation_evaluation X.obj X.objᘁ)
          evaluation_coevaluation' := ObjectProperty.hom_ext _
            (ExactPairing.evaluation_coevaluation X.obj X.objᘁ) } }

/-- The centralizer of a class of objects of a left rigid braided category is left rigid:
the left dual of an object of the centralizer lies in the centralizer, with the evaluation
and the coevaluation of the ambient category. -/
instance centralizer_leftRigidCategory [LeftRigidCategory C] (P : ObjectProperty C) :
    LeftRigidCategory (braidedCentralizer P).FullSubcategory where
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, centralizer_of_exactPairing_left X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ (ᘁX.obj) X.obj)
          evaluation' := ObjectProperty.homMk (ε_ (ᘁX.obj) X.obj)
          coevaluation_evaluation' := ObjectProperty.hom_ext _
            (ExactPairing.coevaluation_evaluation (ᘁX.obj) X.obj)
          evaluation_coevaluation' := ObjectProperty.hom_ext _
            (ExactPairing.evaluation_coevaluation (ᘁX.obj) X.obj) } }

/-- Both duals of an object centralizing `P` still centralize `P`. -/
instance [RigidCategory C] (P : ObjectProperty C) :
    RigidCategory (braidedCentralizer P).FullSubcategory where

end CatLib
