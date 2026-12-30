/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:28:55 +08:00
-/
module

import CatLib.Classification.RankFour.AdjointE8.Classification

/-! # Tensor classification of adjoint E₈ across independent universes -/

open CategoryTheory CatLib CatLib.FusionTable CatLib.RankFour CatLib.RankFour.AdjointE8

local notation "L" => Model.adjointE8.table_laws
universe u v u' v'

example (P : Realization.{u,v} ℂ L) (Q : Realization.{u',v'} ℂ L) :
    P.identification.BasedEquivalent Q.identification ↔
      (parameter P).dimension = (parameter Q).dimension ∧
      (parameter P).scalar = (parameter Q).scalar :=
  (based_parameter_iff P Q).trans AdjointE8.Parameter.ext_iff

example {C : Type u} [CategoryTheory.Category.{v} C] [FusionCategory ℂ C] (h : Model.adjointE8.Represents C) :
    ∃! p, TensorCategory.IsTensorEquivalent ℂ C (representative p).C :=
  unique_form h

example : Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ L)) = 8 := tensorCount

example : Nat.card (Realization.DimensionFiber.{u,v} L perron) = 2 := pseudoUnitary_count

#print axioms CatLib.TensorLink.monoidal_of_spanned
#print axioms CatLib.RankFour.FourWords.products
#print axioms CatLib.RankFour.AdjointE8.normal_form
#print axioms CatLib.RankFour.AdjointE8.common_frame
#print axioms CatLib.RankFour.AdjointE8.Frame.equivalence
#print axioms CatLib.RankFour.AdjointE8.parameter_eq_iff
#print axioms CatLib.RankFour.AdjointE8.unique_form
#print axioms CatLib.RankFour.AdjointE8.same_dimension_iff
#print axioms CatLib.RankFour.AdjointE8.conjugate_equivalence
#print axioms CatLib.RankFour.AdjointE8.tensorCount
#print axioms CatLib.RankFour.AdjointE8.dimensionFiberCount
