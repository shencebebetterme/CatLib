/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:38:07 +08:00
-/
module

import CatLib.Classification.RankFive.Integral

/-! # Integral rank-five classification and group models -/

noncomputable section
open CatLib CatLib.RankFive CategoryTheory FusionTable

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

example (rank : Nat.card (SimpleClass C) = 5) (int : IsIntegralFusion (C := C) ℂ) :
    ∃! r : IntegralRule, Relabels (categoryRule ℂ C) r.table :=
  IntegralRule.classification.mp ⟨rank,int⟩

example (rank : Nat.card (SimpleClass C) = 5) (int : IsIntegralFusion (C := C) ℂ)
    (dim : fusionGlobalFPDim (C := C) ℂ = 24) :
    Relabels (categoryRule ℂ C) (table .repS4) :=
  (IntegralRule.relabels_iff_order rank int .repS4).mpr (by norm_num [IntegralRule.order,dim])

end

example {C : Type*} [Category* C] [FusionCategory ℂ C]
    (h : Relabels (categoryRule ℂ C) (table .repA5)) :
    Nat.card (SimpleClass C) = 5 ∧ IsIntegralFusion (C := C) ℂ ∧
      fusionGlobalFPDim (C := C) ℂ = (60 : ℕ) :=
  IntegralRule.invariants (r := .repA5) h

example {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    (rank : Nat.card (SimpleClass C) = 5) :
    ∃! r : IntegralRule, Relabels (categoryRule ℂ C) r.table :=
  IntegralRule.symmetric_coverage rank

example (r : IntegralRule) : Realization.{1,0,0} ℂ (table_laws r.model) :=
  r.realization

example : Realization.{1,0,0} ℂ (table_laws .repD14) := IntegralRule.repD14.realization
example : Realization.{1,0,0} ℂ (table_laws .repAffine20) := IntegralRule.repAffine20.realization
example : Realization.{1,0,0} ℂ (table_laws .repFrobenius21) :=
  IntegralRule.repFrobenius21.realization
example : Realization.{1,0,0} ℂ (table_laws .repS4) := IntegralRule.repS4.realization
example : Realization.{1,0,0} ℂ (table_laws .repA5) := IntegralRule.repA5.realization

example : IntegralRule.vecC5.realization.C = FDRep ℂ (Multiplicative (ZMod 5)) := rfl
example : IntegralRule.tyKlein.realization.C = FDRep ℂ (DihedralGroup 4) := rfl
example : IntegralRule.repD14.realization.C = FDRep ℂ (DihedralGroup 7) := rfl
example : IntegralRule.repAffine20.realization.C = FDRep ℂ Affine20 := rfl
example : IntegralRule.repFrobenius21.realization.C = FDRep ℂ Frobenius21 := rfl
example : IntegralRule.repS4.realization.C = FDRep ℂ (Equiv.Perm (Fin 4)) := rfl
example : IntegralRule.repA5.realization.C = FDRep ℂ (alternatingGroup (Fin 5)) := rfl

attribute [local instance] Abelian.hasFiniteBiproducts

example (r : IntegralRule) :
    ∃ P : RibbonRealization.{1,0} ℂ (table_laws r.model), ¬ IsMugerNondegenerate P.C :=
  r.realized_degenerate

#print axioms IntegralRule.classification
#print axioms IntegralRule.group_coverage
#print axioms IntegralRule.realized_degenerate
#print axioms IntegralRule.realization
#print axioms card_cyclic_normal_le
