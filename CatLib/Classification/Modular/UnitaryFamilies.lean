/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:06:20 +08:00
-/
module

public import CatLib.Classification.UnitaryBraidedFamilies
public import CatLib.Classification.Modular.PerronClasses

/-! # Unnumbered unitary modular categories

The forgetful map to positive modular models is injective on equivalence
classes. Surjectivity requires unitarizability only for the positive
models in the specified rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitaryFusionModel
open CategoryTheory TensorCategory GradedHilbert FusionCenter ModularRankModel
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
universe u v w

section Family
variable (W : FusionModel.{u,v,0} ℂ → Prop)

structure Modular extends Ribbon W where
  modular : ribbon.IsModular ℂ

@[instance_reducible] instance (P : Modular W) : UMTC P.carrier where
  toUnitaryRibbonFusionCategory := inferInstanceAs (UnitaryRibbonFusionCategory P.toRibbon.carrier)
  modular := P.modular

def modularRelation : Setoid (Modular W) :=
  (ribbonRelation W).comap Modular.toRibbon

theorem modularRelation_iff (P Q : Modular W) :
    (modularRelation W).r P Q ↔ ∃ (F : P.carrier ⥤ Q.carrier) (_ : F.Braided),
      IsUnitaryMonoidalEquivalence F ∧ PreservesTwist F P.ribbon.θ Q.ribbon.θ :=
  ribbonRelation_iff W P.toRibbon Q.toRibbon

theorem modularRelation_iff_braided (P Q : Modular W) :
    (modularRelation W).r P Q ↔ Nonempty (LinearBraidedEquivalence ℂ P.carrier Q.carrier) :=
  ribbonRelation_iff_braided W P.toRibbon Q.toRibbon

def modularCount := Nat.card (Quotient (modularRelation W))

end Family

set_option linter.checkUnivs false in
abbrev ModularOfRank (n : ℕ) :=
  Modular.{u,v} (fun M => Nat.card (SimpleClass M.carrier) = n)

set_option linter.checkUnivs false in
abbrev ModularClasses (n : ℕ) :=
  Quotient (modularRelation.{u,v} (fun M => Nat.card (SimpleClass M.carrier) = n))

namespace ModularOfRank

variable {n : ℕ} (P : ModularOfRank.{u,v} n)

theorem rank : Nat.card (SimpleClass P.carrier) = n := P.member

def positive : Positive.{w} n := by
  let X := ModularRankModel.exists_model_in.{w} (r := P.ribbon) P.modular P.rank
  refine ⟨X.choose,?_⟩
  obtain ⟨E,h⟩ := X.choose_spec
  exact (ModularDataEquiv.ofPreservesTwist ℂ X.choose.twist P.ribbon E h).symm.positive
    P.good.positive

theorem positive_equivalent :
    (positive.{u,v,w} P).val.twist.EquivalentOver ℂ P.ribbon :=
  (ModularRankModel.exists_model_in.{w} (r := P.ribbon) P.modular P.rank).choose_spec

end ModularOfRank

/-- Forget the dagger while retaining the canonical positive ribbon. -/
def modularClasses (n : ℕ)
    (models : ∀ X : Positive.{w} n, Nonempty (UnitaryModel X.val.carrier)) :
    ModularClasses.{u,v} n ≃ Positive.Classes.{w} n := by
  refine quotientEquivOfCover _ _ ModularOfRank.positive ?_ ?_
  · intro P Q
    obtain ⟨E,_⟩ := ModularOfRank.positive_equivalent.{u,v,w} P
    obtain ⟨F,_⟩ := ModularOfRank.positive_equivalent.{u,v,w} Q
    rw [modularRelation_iff_braided]
    exact ⟨fun ⟨L⟩ => ⟨E.trans (L.trans F.symm)⟩,fun ⟨L⟩ => ⟨E.symm.trans (L.trans F)⟩⟩
  · intro X
    obtain ⟨D,c,U,E,_⟩ := (UnitaryModel.nonempty_iff_modular.{u,v} X.val.twist).mp
      ⟨⟨models X,X.property⟩,X.val.modular.modular⟩
    have rank : Nat.card (SimpleClass D) = n :=
      (Nat.card_congr (SimpleClass.equivOfEquivalence E.equiv)).trans
        ((Nat.card_congr X.val.numbering.symm).trans (Nat.card_fin _))
    let P : ModularOfRank.{u,v} n :=
      ⟨⟨.mk ⟨D⟩ (braiding := U.braided) rank,U.ribbon,U.unitaryRibbon⟩,U.modular⟩
    obtain ⟨F,_⟩ := ModularOfRank.positive_equivalent.{u,v,w} P
    exact ⟨P,⟨F.trans E⟩⟩

end CatLib.UnitaryFusionModel
