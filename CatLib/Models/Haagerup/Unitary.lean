/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:12:57 +08:00
-/
module

public import CatLib.Models.Haagerup.Hilbert
public import CatLib.Models.Haagerup.FusionRules
public import CatLib.FusionCategory.UnitaryBimodules
public import CatLib.FusionCategory.Grothendieck.UnitaryRealization
public import CatLib.FusionCategory.Grothendieck.MarkedTable
public import CatLib.TensorCategory.Condensation.SchurNormalization
public import CatLib.TensorCategory.Condensation.SchurMultiplicity
public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.TensorCategory.FreeModule.CentralFull

/-! # A marked unitary realization of H₁

In the six-object Hilbert model, the transported algebra has carrier
`1 ⊕ ρ`. Its multiplicity-free decomposition permits normalization as
a Q-system. The Gram calculation survives that normalization and hence
labels all four simple dagger bimodules with the original H₁ table.
-/

@[expose] public section
noncomputable section
namespace CatLib.Haagerup
open CategoryTheory MonoidalCategory RankFour.Model
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

section Transport
variable {D : Type 1} [CategoryTheory.Category.{0} D] [UnitaryFusionCategory D]
  (E : D ≌ Category) [E.functor.Additive] [E.functor.Linear ℂ]

theorem multiplicity_free_of_equivalence {A : D} (a : E.functor.obj A ≅ algebra.X)
    (i : SimpleClass D) : Module.finrank ℂ (i.rep ⟶ A) ≤ 1 := by
  obtain ⟨j, hj⟩ := labels.surjective (SimpleClass.equivOfEquivalence E i)
  let x : E.functor.obj i.rep ≅ line j :=
    (SimpleClass.mapRepIso E.functor i).symm ≪≫ eqToIso (congrArg SimpleClass.rep hj.symm)
  rw [component_of_equivalence E a j x]
  fin_cases j <;> decide

variable [E.functor.Monoidal]

/-- A normalized algebra on the transported object gives the marked
dagger-bimodule realization of H₁. -/
def h1OfNormalized {A : D} [MonObj A] (a : E.functor.obj A ≅ algebra.X)
    (h : IsNormalizedQSystem A) : FusionTable.UnitaryRealization.{1,0} haagerupH1.table_laws := by
  let c := connected_of_equivalence E a
  letI := connectedBimoduleFusion ℂ (Mon.mk A) h.separable c
  letI := h.bimoduleUnitaryFusion c
  let e := h.daggerBimoduleEquiv
  letI : e.functor.Monoidal := h.daggerBimoduleInclusionMonoidal
  letI : e.functor.Additive := inferInstanceAs h.daggerBimodule.ι.Additive
  letI : e.functor.Linear ℂ := inferInstanceAs (h.daggerBimodule.ι.Linear ℂ)
  have num := h1_numbering_of_equivalence E (Mon.mk A) h.separable a
  exact FusionTable.UnitaryRealization.ofTableEquivalence _ num.choose
    (category_table num.choose num.choose_spec) e

/-- Transport the separability splitting and normalize on the same object. -/
def h1OfEquivalence : FusionTable.UnitaryRealization.{1,0} haagerupH1.table_laws := by
  letI := E.inverseMonoidal
  let A := E.inverse.obj algebra.X
  let a : E.functor.obj A ≅ algebra.X := E.counitIso.app _
  letI : MonObj A := E.inverse.monObjObj algebra.X
  have s : IsSeparableAlgebraObject A := separable.map E.inverse algebra.X
  have n := TensorCategory.one_ne_zero_of_finrank_eq_one ℂ (connected_of_equivalence E a)
  have m := QuantumSchur.commuting_of_finrank_le_one A (multiplicity_free_of_equivalence E a)
  have p := QuantumSchur.exists_normalized A s n m
  letI := MonObj.ofIso p.choose
  exact h1OfNormalized E a p.choose_spec

end Transport

/-- A unitary fusion category with the prescribed H₁ multiplication table. -/
def h1Unitary : FusionTable.UnitaryRealization.{1,0} haagerupH1.table_laws :=
  h1OfEquivalence hilbert.tensorEquivalence

theorem h1_unitary_table :
    categoryTable ℂ h1Unitary.identification.indices = haagerupH1.table :=
  haagerupH1.table_laws.marking_table h1Unitary.identification

end CatLib.Haagerup
