/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:39:44 +08:00
-/
module

import CatLib.Classification.RankFour.AdjointE8.Conjugates

/-! # The E₈ module model, intrinsic central scalar and tensor classes -/

open CategoryTheory CatLib CatLib.FusionTable CatLib.RankFour CatLib.RankFour.AdjointE8

local notation "L" => Model.adjointE8.table_laws

example : IsPrimitiveRoot phase 5 := primitive_phase

example : HasCentralMonodromy (labels 1).rep phase := central_phase

example (P : Realization ℂ L) : Subsingleton (HalfBraiding (P.labels 1).rep) :=
  unique_halfBraiding P.table_eq

example (P : Realization ℂ L) : ∃! p : PivotalStructure P.C, p.IsSpherical :=
  spherical (C := P.C) ⟨P.identification⟩

example : ¬ TensorCategory.IsTensorEquivalent ℂ realization.C
    (realization.conjugate starRingAut).C := not_equivalent_conjugate_model

example : 8 ≤ Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ L)) :=
  eight_le_tensor_count

example : 4 ∣ Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ L)) :=
  ⟨_,tensor_count⟩

#print axioms CatLib.RankFour.AdjointE8.unique_halfBraiding
#print axioms CatLib.RankFour.AdjointE8.central_phase
#print axioms CatLib.RankFour.AdjointE8.dimensionEquiv
#print axioms CatLib.RankFour.AdjointE8.tensor_count
#print axioms CatLib.RankFour.AdjointE8.distinct_pseudoUnitary_forms
#print axioms CatLib.RankFour.AdjointE8.eight_le_tensor_count
