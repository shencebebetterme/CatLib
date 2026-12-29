/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:05:36 +08:00
-/
module

import CatLib.Classification.RankFour.AdjointE8.ParameterClasses

/-! # Central Fibonacci lifts and numerical parameters of adjoint E₈ -/

open CategoryTheory CatLib CatLib.FusionTable CatLib.RankFour CatLib.RankFour.AdjointE8

local notation "L" => Model.adjointE8.table_laws

noncomputable example (P : Realization ℂ L) : Unique (HalfBraiding (P.labels 1).rep) :=
  uniqueCentralLift P.table_eq

example (P : Realization ℂ L) :
    ∃! z : ℂ, IsPrimitiveRoot z 5 ∧ HasCentralMonodromy (P.labels 1).rep z :=
  intrinsic_phase P.table_eq

example (P : Realization ℂ L) :
    ¬ TensorCategory.IsTensorEquivalent ℂ P.C (P.conjugate starRingAut).C :=
  not_equivalent_star P

example : Nat.card AdjointE8.Parameter = 8 := AdjointE8.Parameter.card

example (p q : AdjointE8.Parameter) :
    TensorCategory.IsTensorEquivalent ℂ (representative p).C (representative q).C ↔ p = q :=
  representative_iff p q

example : 8 ∣ Nat.card (Quotient (Realization.tensorSetoid.{1,0} ℂ L)) :=
  eight_dvd_tensor_count

#print axioms CatLib.GrothendieckRing.of_eq_iff_iso
#print axioms CatLib.Fibonacci.Split.trivalent_phase
#print axioms CatLib.RankFour.AdjointE8.uniqueCentralLift
#print axioms CatLib.RankFour.AdjointE8.intrinsic_phase
#print axioms CatLib.RankFour.AdjointE8.Parameter.card
#print axioms CatLib.RankFour.AdjointE8.Parameter.realized
#print axioms CatLib.RankFour.AdjointE8.representative_iff
#print axioms CatLib.RankFour.AdjointE8.tensor_count_fiber
