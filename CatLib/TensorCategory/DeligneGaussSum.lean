/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.TensorCategory.Pivotal.Twist
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Simples
public import CatLib.TensorCategory.FusionSubcategory
public import CatLib.TensorCategory.ProdBraided
public import CatLib.TensorCategory.Ribbon
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section
/-! # Gauss sums of a Deligne product -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u₁ u₂ u₃

namespace CatLib.TensorCategory

section ProdPairing

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]

/-- The componentwise exact pairing in a product of monoidal categories. -/
@[reducible]
def prodExactPairing (X X' : C) (Y Y' : D) [ExactPairing X X'] [ExactPairing Y Y'] :
    ExactPairing (C := C × D) (X, Y) (X', Y') where
  coevaluation' := Prod.mkHom (η_ X X') (η_ Y Y')
  evaluation' := Prod.mkHom (ε_ X X') (ε_ Y Y')
  coevaluation_evaluation' :=
    Prod.ext (ExactPairing.coevaluation_evaluation X X') (ExactPairing.coevaluation_evaluation Y Y')
  evaluation_coevaluation' :=
    Prod.ext (ExactPairing.evaluation_coevaluation X X') (ExactPairing.evaluation_coevaluation Y Y')

end ProdPairing

end CatLib.TensorCategory
