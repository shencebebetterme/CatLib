/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:49:03 +08:00
-/
module

public import CatLib.Classification.DihedralUnitary
public import CatLib.Classification.Modular.Pointed.Catalog
public import CatLib.Classification.RankThree.EvenE6.Unitary
public import CatLib.FusionCategory.Pointed.RankOne
public import CatLib.FusionCategory.Pointed.Unitarity
public import CatLib.Models.Fibonacci.Unitary
public import CatLib.Models.Ising.TensorClassification
public import CatLib.Models.RankThree.UnitaryRealizations
public import CatLib.Models.TambaraYamagami.Unitary

/-!
# Unitarity through rank three

All the pseudo-unitary tensor classes have Hilbert models, with no
assumption of a braiding. For the pointed rules we use a single
cochain construction in every rank. The two Ising signs come from
Tambara–Yamagami and all three S₃ phases use the dihedral length
function. The two even E₆ models differ by complex conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096

/-- Every tensor class of each small group ring has a Hilbert model,
including the classes for which no braiding exists. -/
theorem LowRankPointed.Shape.unitary (s : LowRankPointed.Shape)
    (P : Realization ℂ s.rule.entry.laws) : Nonempty (UnitaryModel P.C) := by
  let := PointedFusionCategory.ofExisting ℂ P.C (s.pointed P)
  exact PointedFusionCategory.unitaryModel P.C

/-- The rank-one case follows from pointedness. -/
theorem RankOne.unitary_of_pseudoUnitary (P : Realization ℂ (RankOne.entry ()).laws)
    (_ : IsPseudoUnitary P.C) : Nonempty (UnitaryModel P.C) := by
  have one : Nat.card (SimpleClass P.C) = 1 :=
    (Nat.card_congr P.labels.symm).trans (Nat.card_fin 1)
  let := PointedFusionCategory.ofExisting ℂ P.C (pointed_of_rank_one ℂ one)
  exact PointedFusionCategory.unitaryModel P.C

theorem RankTwo.unitary_of_pseudoUnitary (i : Fin 2)
    (P : Realization ℂ (LowRankModular.rows 2 i).laws) (p : IsPseudoUnitary P.C) :
    Nonempty (UnitaryModel P.C) := by
  fin_cases i
  · exact LowRankPointed.Shape.unitary .cyclicTwo P
  · let V : Fibonacci.Numbering P.C := .ofTable P.labels P.table_eq
    exact (V.pseudoUnitary_iff.mp p).symm.unitaryModel ⟨Fibonacci.unitaryModel⟩

/-- Both normalizations of the Ising associator are unitary. -/
theorem Ising.Marking.unitary {C : Type*} [Category* C] [FusionCategory ℂ C]
    (Q : Ising.Marking C) : Nonempty (UnitaryModel C) :=
  Q.tensor.symm.unitaryModel ⟨TambaraYamagami.unitaryModel
    (TambaraYamagami.cyclicBicharacter 2) (TambaraYamagami.cyclicTau 2 Q.sign)⟩

theorem RankThree.unitary_of_pseudoUnitary (m : RankThree.Model)
    (P : FusionTable.Realization ℂ (RankThree.table_laws m)) (p : IsPseudoUnitary P.C) :
    Nonempty (UnitaryModel P.C) := by
  cases m
  case pointed => exact LowRankPointed.Shape.unitary .cyclicThree P
  case ising => exact Ising.Marking.unitary P.identification
  case repS3 => exact RepS3.Marking.unitary P.identification
  case evenE6 => exact EvenE6.unitary_of_pseudoUnitary P p
  case evenSU2Five =>
    exact FusionTable.UnitaryRealization.of_perronCount_one
      (RankThree.unitaryRealization .evenSU2Five).marked
      (RankThree.perronCount_eq .evenSU2Five) P p

/-- In ranks one through three pseudo-unitarity exactly characterizes
the existence of an actual linear tensor model on Hilbert spaces. -/
theorem unitary_iff_pseudoUnitary_of_rank_le_three {C : Type*} [Category* C]
    [FusionCategory ℂ C] (rank : Nat.card (SimpleClass C) ≤ 3) :
    Nonempty (UnitaryModel C) ↔ IsPseudoUnitary C := by
  apply UnitaryModel.iff_of_pseudoUnitary
  intro pu
  by_cases three : Nat.card (SimpleClass C) = 3
  · obtain ⟨m,⟨Q⟩⟩ := (RankThree.rank_iff_supported ⟨C⟩).mp three
    exact RankThree.unitary_of_pseudoUnitary m ⟨C,Q⟩ pu
  by_cases two : Nat.card (SimpleClass C) = 2
  · obtain ⟨i,⟨Q⟩⟩ := (RankTwo.rank_iff_supported ⟨C⟩).mp two
    exact RankTwo.unitary_of_pseudoUnitary i ⟨C,Q⟩ pu
  let := SimpleClass.fintype ℂ C
  have pos : 0 < Nat.card (SimpleClass C) :=
    Nat.card_pos_iff.mpr ⟨⟨fusionUnitClass ℂ⟩,inferInstance⟩
  have one : Nat.card (SimpleClass C) = 1 := by omega
  obtain ⟨i,⟨Q⟩⟩ := (RankOne.rank_iff_supported ⟨C⟩).mp one
  exact RankOne.unitary_of_pseudoUnitary ⟨C,Q⟩ pu

end CatLib
