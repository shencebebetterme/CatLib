/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:51:02 +08:00
-/
import CatLib.Classification.RankFive.NearGroupFour.Classes

/-! # The two near-group rows of multiplicity four and their six tensor classes -/

open CategoryTheory CatLib CatLib.NearGroupFour

noncomputable section

example : FusionTable.UnitaryRealization.{1,0} (RankFive.table_laws .nearGroupKlein) :=
  unitaryRealization .klein

example : FusionTable.UnitaryRealization.{1,0} (RankFive.table_laws .nearGroupC4) :=
  unitaryRealization .cyclic

example (s : Shape) : UnitaryFusionCategory (unitaryModel s).Category := inferInstance

example (s : Shape) :
    categoryTable ℂ (unitaryRealization s).identification.indices 4 4 4 = 4 := by
  rw [unitary_table]
  cases s <;> decide +kernel

example (s : Shape) : fusionGlobalFPDim (C := (unitaryRealization s).C) ℂ =
    16 + 8 * Real.sqrt 2 := global_fp (unitaryRealization s).toRealization

example (s : Shape) : fusionFPDim ℂ ((unitaryRealization s).identification.indices 4).rep =
    2 + 2 * Real.sqrt 2 := fp (unitaryRealization s).toRealization 4

example (P : FusionTable.Realization ℂ (RankFive.table_laws .nearGroupKlein))
    (Q : FusionTable.Realization ℂ (RankFive.table_laws .nearGroupC4)) :
    ¬ TensorCategory.IsTensorEquivalent ℂ P.C Q.C := by
  intro h
  cases shape_of_equivalent (s := .klein) (t := .cyclic) P Q h

#print axioms CatLib.NearGroupFour.pentagon
#print axioms CatLib.NearGroupFour.certificate
#print axioms CatLib.NearGroupFour.unitaryRealization
#print axioms CatLib.NearGroupFour.maximal_multiplicity
#print axioms CatLib.NearGroupFour.shape_of_equivalent

example (s : Shape) {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 5 ≃ SimpleClass C) (h : categoryTable ℂ e = RankFive.table (row s)) :
    ∃! b : Marks s, TensorCategory.IsTensorEquivalent ℂ (Galois.representative s b).C C :=
  exists_unique s e h

example : Nat.card (Quotient (tensorRel .klein)) = 2 := tensor_card .klein
example : Nat.card (Quotient (tensorRel .cyclic)) = 4 := tensor_card .cyclic
example : Nat.card (Quotient familyRel) = 6 := family_card

#print axioms CatLib.NearGroupFour.equivalent_iff
#print axioms CatLib.NearGroupFour.exists_unique
#print axioms CatLib.NearGroupFour.tensor_card
#print axioms CatLib.NearGroupFour.family_card
