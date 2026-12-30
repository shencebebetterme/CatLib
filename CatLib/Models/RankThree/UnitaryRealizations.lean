/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.RankThree.Realizations
public import CatLib.Models.GradedHilbert.MarkedTable
public import CatLib.Models.Ising.Unitary
public import CatLib.Models.EvenE6.Unitary
public import CatLib.Models.GradedVec.CyclicThreeFusion
public import CatLib.Models.RepS3.Fusion

/-! # The unitary realization clause of the rank-three classification -/

-- Higher-rank constructions import these models before any classification theorem.
assert_not_exists CatLib.RankTwo.classification CatLib.RankThree.grothendieck_ring_classification

@[expose] public section
noncomputable section
open CategoryTheory CatLib
namespace CatLib.RankThree

/-- A complex categorification of a listed ring together with a unitary
tensor model, related by a complex-linear strong monoidal equivalence. -/
structure UnitaryRealization (a : Model) extends Realization a where
  unitary : GradedHilbert.UnitaryModel C

def UnitaryRealization.ofTable {a : Model} (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]
    (e : Fin 3 ≃ SimpleClass C) (h : categoryTable ℂ e = table a) (U : GradedHilbert.UnitaryModel C) :
    UnitaryRealization a where
  toRealization := Realization.ofTable C e h
  unitary := U

/-- Each of the five rank-three based rings has a unitary realization. -/
def unitaryRealization : (a : Model) → UnitaryRealization a
  | .pointed => .ofTable _ _ CyclicThree.category_table
      (GradedHilbert.ofRealRecoupling CyclicThree.recoupling CyclicThree.symbol_real)
  | .ising => .ofTable _ _ ising_categoryTable isingUnitaryModel
  | .repS3 => .ofTable _ _ RepS3.Orthogonal.category_table
      (GradedHilbert.ofRealRecoupling RepS3.Orthogonal.recoupling RepS3.Orthogonal.symbol_real)
  | .evenE6 => .ofTable _ _ EvenE6.categoryTable_eq EvenE6.unitaryModel
  | .evenSU2Five => .ofTable _ _ EvenSU2Five.category_table
      (GradedHilbert.ofRealRecoupling EvenSU2Five.recoupling (fun _ _ _ _ _ _ => Complex.conj_ofReal _))

/-- Transport the specified based-ring identification to the Hilbert model. -/
def UnitaryRealization.marked {a : Model} (P : UnitaryRealization a) :
    FusionTable.UnitaryRealization.{1,0} (table_laws a) :=
  (table_laws a).unitaryRealization P.identification P.unitary

/-- The intrinsic unitary fusion category presenting the selected rank-three row.
The grading and Hilbert tensor product are those of the corresponding recoupling model. -/
abbrev UnitaryCategory (a : Model) := (unitaryRealization a).unitary.Category

theorem marked_indices (a : Model) :
    (unitaryRealization a).marked.labels = (unitaryRealization a).identification.indices.trans
      (SimpleClass.equivOfEquivalence (unitaryRealization a).unitary.tensorEquivalence.symm) := rfl

/-- The linear strong monoidal equivalence to the category whose numbered simples
realize the selected row of the rank-three table. -/
abbrev unitaryEquivalence (a : Model) :
    UnitaryCategory a ≌ (unitaryRealization a).C :=
  (unitaryRealization a).unitary.tensorEquivalence

example (a : Model) : UnitaryFusionCategory (UnitaryCategory a) := inferInstance
example (a : Model) : (unitaryEquivalence a).functor.Monoidal := inferInstance
example (a : Model) : (unitaryEquivalence a).functor.Linear ℂ := inferInstance

end CatLib.RankThree
