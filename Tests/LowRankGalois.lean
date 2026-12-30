/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:09:31 +08:00
-/
module

import CatLib.Classification.LowRankGalois

/-! # Recognition of the exceptional tensor class through rank five -/

open CategoryTheory CatLib CatLib.TensorCategory
universe u v
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

example [Fintype (SimpleClass C)] (P : Fibonacci.SquareFactors C) :
    IsPseudoUnitary C ↔ IsTensorEquivalent ℂ C Fibonacci.Square.standardProduct.C :=
  P.pseudoUnitary_iff

example : ¬ HasPseudoUnitaryConjugate Fibonacci.Square.mixedModel.C :=
  Fibonacci.Square.mixed_no_pseudoUnitary_conjugate

example (rank : Nat.card (SimpleClass C) ≤ 5) :
    ¬ HasPseudoUnitaryConjugate C ↔ IsTensorEquivalent ℂ C Fibonacci.Square.mixedModel.C :=
  no_pseudoUnitary_conjugate_iff_mixed rank

example (rank : Nat.card (SimpleClass C) = 4) (dim : globalDim ℂ C = 5) :
    ¬ HasPseudoUnitaryConjugate C :=
  (no_pseudoUnitary_conjugate_iff_rank_and_dimension (rank.trans_le (by decide))).mpr ⟨rank,dim⟩

example :
    Nat.card (Quotient (FusionModel.tensorRelation.{u,v} LowRankRules.exceptional)) = 1 :=
  LowRankRules.exceptional_count

#print axioms Fibonacci.SquareFactors.pseudoUnitary_iff
#print axioms Fibonacci.Square.mixed_no_pseudoUnitary_conjugate
#print axioms no_pseudoUnitary_conjugate_iff_rank_and_dimension
#print axioms no_pseudoUnitary_conjugate_iff_mixed
#print axioms LowRankRules.exceptional_count
