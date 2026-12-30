/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:40:25 +08:00
-/
module

import CatLib.Classification.RankFive.Izumi.Unitary
import CatLib.Models.IzumiXu.UnitaryEquivariantization

/-! # Descent, compatible unitary representatives and conjugate branches -/

open CategoryTheory CatLib CatLib.CyclicTwo CatLib.CategoricalGroupAction
open CatLib.RankFive CatLib.FusionTable CatLib.GradedHilbert
local notation "L" => table_laws Model.izumiEquivariantization
universe u v

example (P : Realization.{u,v} ℂ L) :
    Nonempty (UnitaryModel P.C) ↔ IsPseudoUnitary P.C :=
  Izumi.unitaryModel_iff P.table_eq

example (P : Realization.{u,v} ℂ L) (p : IsPseudoUnitary P.C) :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction Two D) (_ : TensorGroupAction ℂ Two D)
      (E : P.C ≌ EquivariantObject Two D) (_ : E.functor.Monoidal)
      (_ : E.functor.Additive) (_ : E.functor.Linear ℂ)
      (U : UnitaryModel D) (V : UnitaryModel P.C),
      U.RealizesForget Two (V.postcompose E) := by
  obtain ⟨D,c,d,g,t,_,E,m,a,l,U,V,_,_,w⟩ := Izumi.unitary_reduction P.table_eq p
  exact ⟨D,c,d,g,t,E,m,a,l,U,V,w⟩

example : UnitaryRealization.unitaryTensorCount L = Realization.pseudoUnitaryCount L :=
  UnitaryRealization.unitaryTensorCount_eq L Izumi.unitary_of_pseudoUnitary

example (σ : ℂ ≃ₐ[ℚ] ℂ) :
    Nonempty (UnitaryModel (IzumiXu.Reflection.realization.conjugate σ.toRingEquiv).C) ↔
      σ (Real.sqrt 3 : ℂ) = (Real.sqrt 3 : ℂ) :=
  Izumi.unitary_conjugate_iff _ IzumiXu.Reflection.unitaryModel.pseudoUnitary σ

#print axioms CatLib.EquivariantObject.globalDim
#print axioms CatLib.EquivariantObject.pseudoUnitary_iff
#print axioms CatLib.GradedHilbert.UnitaryModel.realizesForget_along
#print axioms CatLib.RankFive.Izumi.unitary_reduction
#print axioms CatLib.RankFive.Izumi.unitaryModel_iff
#print axioms CatLib.RankFive.Izumi.unitary_conjugate_iff
#print axioms CatLib.RankFive.Izumi.exists_unitary_conjugate
#print axioms CatLib.RankFive.Izumi.unitaryClasses
