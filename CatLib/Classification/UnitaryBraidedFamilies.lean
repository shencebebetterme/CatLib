/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:02:02 +08:00
-/
module

public import CatLib.Classification.UnitaryFusionModels
public import CatLib.Classification.UnitaryBraidedModels
public import CatLib.Classification.BraidedPerronCounts

/-! # Unitary braided and ribbon classes in a family of fusion categories

No rank or simple-object numbering is part of a representative.
The tensor category may be constrained by any equivalence-invariant
property. The braiding need not be nondegenerate.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitaryFusionModel
open CategoryTheory TensorCategory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe u v
variable (W : FusionModel.{u,v,0} ℂ → Prop)

/-- The original dagger is retained. Every compatible braiding is unitary. -/
structure Braided extends UnitaryFusionModel.{u,v} where
  [braiding : BraidedCategory carrier]
  member : W toUnitaryFusionModel.toFusionModel

attribute [instance] Braided.braiding

@[instance_reducible] instance (P : Braided W) : UnitaryBraidedFusionCategory P.carrier :=
  { P.fusion with braided := P.braiding, braiding_unitary := Unitary.automatic_braiding }

def braidedRelation : Setoid (Braided W) :=
  LinearBraidedEquivalence.familySetoid ℂ (fun P : Braided W => P.carrier)

theorem braidedRelation_iff (P Q : Braided W) :
    (braidedRelation W).r P Q ↔
      ∃ (F : P.carrier ⥤ Q.carrier) (_ : F.Braided), IsUnitaryMonoidalEquivalence F :=
  (isBraidedEquivalent_iff_nonempty ℂ P.carrier Q.carrier).symm.trans
    isBraidedEquivalent_iff_unitary

def braidedCount := Nat.card (Quotient (braidedRelation W))

structure Ribbon extends Braided W where
  ribbon : RibbonStructure carrier
  good : IsUnitaryRibbon ribbon

@[instance_reducible] instance (P : Ribbon W) : UnitaryRibbonFusionCategory P.carrier where
  toPremodularCategory := PremodularCategory.ofRibbon ℂ P.ribbon
  cstar := P.fusion.cstar
  unitaryMonoidal := P.fusion.unitaryMonoidal
  unitaryRibbon := P.good

def ribbonRelation : Setoid (Ribbon W) :=
  RibbonStructure.familySetoid ℂ (C := fun P : Ribbon W => P.carrier) Ribbon.ribbon

theorem ribbonRelation_iff_braided (P Q : Ribbon W) :
    (ribbonRelation W).r P Q ↔ (braidedRelation W).r P.toBraided Q.toBraided :=
  RibbonStructure.equivalentOver_iff_braided_of_positive P.good.positive Q.good.positive

theorem ribbonRelation_iff (P Q : Ribbon W) :
    (ribbonRelation W).r P Q ↔ ∃ (F : P.carrier ⥤ Q.carrier) (_ : F.Braided),
      IsUnitaryMonoidalEquivalence F ∧ PreservesTwist F P.ribbon.θ Q.ribbon.θ :=
  RibbonStructure.equivalentOver_iff_unitary P.good.positive Q.good.positive

def ribbonCount := Nat.card (Quotient (ribbonRelation W))

/-- On classes, forgetting the ribbon is a bijection, without any
assumption on the other tensor categories in the family. -/
def ribbonClasses : Quotient (ribbonRelation W) ≃ Quotient (braidedRelation W) := by
  refine quotientEquivOfCover _ _ Ribbon.toBraided (ribbonRelation_iff_braided W) ?_
  intro P
  obtain ⟨r,u,_⟩ := Unitary.existsUnique_unitaryRibbon (C := P.carrier)
  exact ⟨⟨P,r,u⟩,(braidedRelation W).refl P⟩

theorem ribbonCount_eq : ribbonCount W = braidedCount W := Nat.card_congr (ribbonClasses W)

def forgetBraided (P : Braided W) :
    FusionModel.Braidings (fun M => W M ∧ IsPseudoUnitary M.carrier) :=
  ⟨forget W ⟨P.toUnitaryFusionModel,P.member⟩,P.braiding⟩

variable (closed : ∀ {P Q : FusionModel.{u,v,0} ℂ},
    IsTensorEquivalent ℂ P.carrier Q.carrier → W P → W Q)
    (models : ∀ M, W M → BraidedCategory M.carrier →
      IsPseudoUnitary M.carrier → Nonempty (UnitaryModel M.carrier))

/-- A tensor unitarization hypothesis suffices, without any
extra compatibility assumptions on the specified braiding. -/
def braidedPerronEquiv :
    Quotient (braidedRelation W) ≃ FusionModel.PseudoUnitaryBraidedClasses W := by
  refine quotientEquivOfCover _ _ (forgetBraided W) (fun _ _ => Iff.rfl) ?_
  rintro ⟨⟨M,w,p⟩,b⟩
  obtain ⟨D,c,U,e⟩ := (UnitaryModel.nonempty_iff_braided.{u,v} M.carrier).mp (models M w b p)
  let R : UnitaryFusionModel.{u,v} := ⟨D⟩
  have h := closed (P := M) (Q := R.toFusionModel) e.isTensorEquivalent.symm w
  exact ⟨.mk R (braiding := U.braided) h,(isBraidedEquivalent_iff_nonempty ℂ D M.carrier).mp e⟩

def ribbonPerronEquiv :
    Quotient (ribbonRelation W) ≃ FusionModel.PseudoUnitaryBraidedClasses W :=
  (ribbonClasses W).trans (braidedPerronEquiv W closed models)

include closed models in
theorem braidedCount_eq : braidedCount W = FusionModel.pseudoUnitaryBraidedCount W :=
  Nat.card_congr (braidedPerronEquiv W closed models)

end CatLib.UnitaryFusionModel
