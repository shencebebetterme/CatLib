/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:18:59 +08:00
-/
module

public import CatLib.Classification.UnitaryBraidedCounts
public import CatLib.Classification.Modular.UnitaryCounts

/-! # Unmarked unitary equivalences and exact counts through rank five -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib FusionTable TensorCategory FusionCenter
open LowRankRules ModularRankModel UnitaryFusionModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe u v w

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C) (h : Nat.card (SimpleClass C) ≤ 5)
include h

example : (∃ (D : Type u) (_ : Category.{v} D) (_ : UnitaryBraidedFusionCategory D),
    IsBraidedEquivalent ℂ D C) ↔ IsPseudoUnitary C :=
  braidedUnitary_iff h

example : (∃ (D : Type u) (_ : Category.{v} D) (U : UnitaryRibbonFusionCategory D),
    RibbonStructure.EquivalentOver ℂ U.ribbon r) ↔ PositiveRibbon r :=
  ribbonUnitary_iff r h

example (m : r.IsModular ℂ) (p : PositiveRibbon r) :
    ∃ (D : Type u) (_ : Category.{v} D) (U : UMTC D),
      RibbonStructure.EquivalentOver ℂ U.ribbon r :=
  (modularUnitary_iff r h).mpr ⟨p,m⟩

end

example {n : ℕ} (P Q : ModularOfRank.{u,v} n) :
    (modularRelation (fun X => Nat.card (SimpleClass X.carrier) = n)).r P Q ↔
      ∃ (F : P.carrier ⥤ Q.carrier) (_ : F.Braided),
        IsUnitaryMonoidalEquivalence F ∧ PreservesTwist F P.ribbon.θ Q.ribbon.θ :=
  modularRelation_iff _ _ _

example : UnitaryModularRealization.unitaryModularCount
    RankFour.Model.fibonacciSquared.table_laws = 3 :=
  congrArg (fun p => p.2.2) (unitary_row_counts (.four .fibonacciSquared))

example : UnitaryBraidedRealization.unitaryBraidedCount (RankFive.table_laws .tyKlein) = 20 ∧
    UnitaryModularRealization.unitaryModularCount (RankFive.table_laws .tyKlein) = 0 :=
  ⟨congrArg Prod.fst (unitary_row_counts (.five .tyKlein)),
    congrArg (fun p => p.2.2) (unitary_row_counts (.five .tyKlein))⟩

example : UnitaryModularRealization.unitaryModularCount (RankFive.table_laws .su2Level4) = 4 :=
  congrArg (fun p => p.2.2) (unitary_row_counts (.five .su2Level4))

example : ModularClasses.{u,v} 5 ≃ Positive.Data.{w} 5 :=
  unitaryModularData (by decide)

example : Nat.card (Positive.Data.{u} 4) = 18 :=
  Positive.card_data (by decide : 4 ≤ 5)

example : braidedCount.{u,v} family = 100 ∧ ribbonCount.{u,v} family = 100 ∧
    modularCount.{u,v} family = 44 :=
  ⟨unitary_braided_counts.1,unitary_braided_counts.2,unitary_modular_counts⟩

example : ribbonCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) ≤ 5) = 101 ∧
    modularCount.{u,v} (fun P => Nat.card (SimpleClass P.carrier) ≤ 5) = 45 :=
  ⟨unitary_braided_counts_through_five.2,unitary_modular_counts_through_five⟩
