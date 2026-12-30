/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:26:12 +08:00
-/
import CatLib.Classification.RankFive.NearGroupFour.UnitaryClasses
import CatLib.Classification.RankFour.IzumiXu.Unitary

/-! # Unitary recognition in the C₃, C₄ and Klein near-group rows of multiplicity at least three -/

open CategoryTheory CatLib CatLib.TensorCategory CatLib.FusionTable
open CatLib.GradedHilbert

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace NearGroupFourTests
open CatLib.NearGroupFour

example : UnitaryRealization.unitaryTensorCount (RankFive.table_laws .nearGroupKlein) = 1 :=
  unitary_card .klein

example : UnitaryRealization.unitaryTensorCount (RankFive.table_laws .nearGroupC4) = 2 :=
  unitary_card .cyclic

example (b : Bool) : Nonempty (UnitaryModel (Galois.representative .cyclic (false,b)).C) :=
  (Galois.chosen_unitary_iff .cyclic (false,b)).mpr rfl

example (b : Bool) : ¬ Nonempty (UnitaryModel (Galois.representative .cyclic (true,b)).C) :=
  (Galois.chosen_unitary_iff .cyclic (true,b)).not.mpr (by change true ≠ false; decide)

example : ¬ Nonempty (UnitaryModel (Galois.representative .klein true).C) :=
  (Galois.chosen_unitary_iff .klein true).not.mpr (by change true ≠ false; decide)

example (s : Shape) (σ : ℂ ≃+* ℂ) :
    IsPseudoUnitary (Galois.Space s σ) ↔ σ positiveVacuum = positiveVacuum :=
  Galois.pseudoUnitary_iff s σ

universe u v

example (s : Shape) {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 5 ≃ SimpleClass C) (h : categoryTable ℂ e = RankFive.table (row s)) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : UFC D), IsTensorEquivalent ℂ D C) ↔
      IsPseudoUnitary C :=
  (UnitaryModel.nonempty_iff_universes C).symm.trans (unitaryModel_iff s e h)

example (s : Shape) {C : Type*} [Category* C] [UFC C]
    (e : Fin 5 ≃ SimpleClass C) (h : categoryTable ℂ e = RankFive.table (row s)) :
    ∃! b, ∃ (F : (Galois.orientedRealization s b).C ⥤ C) (_ : F.Monoidal),
      IsUnitaryMonoidalEquivalence F :=
  recognize_unitary s e h

end NearGroupFourTests

namespace IzumiXuTests
open CatLib.IzumiXu

example : UnitaryRealization.unitaryTensorCount RankFour.Model.nearGroupC3Three.table_laws = 2 :=
  Classification.unitary_card .three

example : UnitaryRealization.unitaryTensorCount RankFour.Model.nearGroupC3Six.table_laws = 2 :=
  Classification.unitary_card .six

example (s : Branch) (b : Bool) :
    Nonempty (UnitaryModel (Galois.Space s (Galois.automorphism s (b,false)))) :=
  (Galois.chosen_unitary_iff s (b,false)).mpr rfl

example (s : Branch) (b : Bool) :
    ¬ Nonempty (UnitaryModel (Galois.Space s (Galois.automorphism s (b,true)))) :=
  (Galois.chosen_unitary_iff s (b,true)).not.mpr (by change true ≠ false; decide)

example (s : Branch) (σ : ℂ ≃+* ℂ) :
    IsPseudoUnitary (Galois.Space s σ) ↔ σ (Galois.d s) = Galois.d s :=
  Galois.pseudoUnitary_iff s σ

universe u v

example (s : Branch) {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 4 ≃ SimpleClass C) (h : categoryTable ℂ e = (row s).table) :
    (∃ (D : Type u) (_ : CategoryTheory.Category.{v} D) (_ : UFC D), IsTensorEquivalent ℂ D C) ↔
      IsPseudoUnitary C :=
  (UnitaryModel.nonempty_iff_universes C).symm.trans (Classification.unitaryModel_iff s e h)

example (s : Branch) {C : Type*} [Category* C] [UFC C]
    (e : Fin 4 ≃ SimpleClass C) (h : categoryTable ℂ e = (row s).table) :
    ∃! b, ∃ (F : (Galois.unitaryRealization s b).C ⥤ C) (_ : F.Monoidal),
      IsUnitaryMonoidalEquivalence F :=
  Classification.recognize_unitary s e h

end IzumiXuTests

#print axioms CatLib.GradedHilbert.UnitaryModel.nonempty_iff_equivalence
#print axioms CatLib.NearGroupFour.unitaryModel_iff
#print axioms CatLib.NearGroupFour.unitary_card
#print axioms CatLib.IzumiXu.Classification.unitaryModel_iff
#print axioms CatLib.IzumiXu.Classification.unitary_card
