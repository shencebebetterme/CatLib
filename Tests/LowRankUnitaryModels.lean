/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:13:27 +08:00
-/
import CatLib.Classification.RankFive.Realizations
import CatLib.Classification.RankFive.Unitarity
import CatLib.Classification.UnitaryFusionModels

/-! # Low-rank unitary models, with and without chosen simple labels -/

open CatLib CategoryTheory FusionTable
noncomputable section
universe u v

example (a : LowRankRules.Row) :
    (LowRankRules.unitaryRealization a).toRealization = LowRankRules.realization a := rfl

example {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d) (lo : 2 ≤ n) (hi : n ≤ 5) :
    (Entry.candidates LowRankRules.entry t).Nonempty ↔
      Nonempty (UnitaryRealization.{u,v} h) :=
  LowRankRules.unitary_candidates_iff h lo hi

-- Universes of both the objects and the morphisms can be changed.
example : Nonempty (UnitaryRealization.{u,v} (RankFive.table_laws .lpr12)) :=
  ⟨(RankFive.unitaryRealization .lpr12).resize⟩

-- This concerns a prescribed categorification, beyond existence for the table.
example (m : RankFive.Model) (P : Realization.{u,v} ℂ (RankFive.table_laws m))
    (p : IsPseudoUnitary P.C) : Nonempty (GradedHilbert.UnitaryModel P.C) :=
  RankFive.unitary_of_pseudoUnitary P p

example (W : FusionModel.{u,v,0} ℂ → Prop) :
    Function.Injective (UnitaryFusionModel.forgetClasses W) :=
  UnitaryFusionModel.forget_injective W

#print axioms CatLib.LowRankRules.unitary_candidates_iff
#print axioms CatLib.RankFive.unitary_of_pseudoUnitary
#print axioms CatLib.UnitaryFusionModel.count_eq
