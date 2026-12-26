/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Duals, pivotal structures and traces in full monoidal subcategories.
-/
public import CatLib.TensorCategory.Pivotal.Chosen
public import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public section
open CatLib
/-! # Rigid and pivotal structures on full monoidal subcategories -/

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace ObjectProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (P : ObjectProperty C) [P.IsMonoidal]

/-- An exact pairing between the underlying objects of two objects of a full monoidal
subcategory is an exact pairing in the subcategory, with the same coevaluation and
evaluation. -/
@[instance_reducible]
def exactPairingFullSubcategory (X Y : P.FullSubcategory) [ExactPairing X.obj Y.obj] :
    ExactPairing X Y where
  coevaluation' := ObjectProperty.homMk (η_ X.obj Y.obj)
  evaluation' := ObjectProperty.homMk (ε_ X.obj Y.obj)
  coevaluation_evaluation' := by
    ext
    exact ExactPairing.coevaluation_evaluation X.obj Y.obj
  evaluation_coevaluation' := by
    ext
    exact ExactPairing.evaluation_coevaluation X.obj Y.obj

end ObjectProperty

end CategoryTheory
