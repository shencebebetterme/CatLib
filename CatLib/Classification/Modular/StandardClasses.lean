/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:28:40 +08:00
-/
module

public import CatLib.Classification.Modular.RuleClasses
public import CatLib.FusionCategory.BraidedResize
public import CatLib.FusionCategory.Frobenius.ModularPullback

/-!
# Representatives of complex modular categories in standard universes

The quotient can be formed using objects in Type 1 and morphisms in Type.
Every complex modular category has such a representative. Equality in
the quotient tests equivalence between the original categories even
in different universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularRankModel
open CategoryTheory TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u v

variable {n : ℕ} {C D : Type*}
    [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    {r : RibbonStructure C} {s : RibbonStructure D}
    (hr : r.IsModular ℂ) (hc : Nat.card (SimpleClass C) = n)
    (hs : s.IsModular ℂ) (hd : Nat.card (SimpleClass D) = n)

include hr hc in
theorem exists_model_in :
    ∃ P : ModularRankModel.{u} n, P.twist.EquivalentOver ℂ r := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨B,c,b,⟨E⟩⟩ := BraidedFusionCategory.exists_model_in.{u} ℂ C
  let := SimpleClass.fintype ℂ C
  let e : Fin n ≃ SimpleClass B :=
    (Fintype.equivFinOfCardEq (show Fintype.card (SimpleClass C) = n by
      rwa [← Nat.card_eq_fintype_card])).symm.trans
      (SimpleClass.equivOfEquivalence E.equiv).symm
  let := PremodularCategory.ofRibbon ℂ (r.pullback E.equiv.functor)
  have h := Frobenius.modular_pullback ℂ E.equiv r (r.isMugerNondegenerate_of_isModular ℂ hr)
  exact ⟨{ carrier := B, modular := ModularFusionCategory.ofModular ℂ h, numbering := e },
    E, fun X => r.map_pullback E.equiv.functor X⟩

include hr hc in
theorem exists_standard :
    ∃ P : ModularRankModel.{1} n, P.twist.EquivalentOver ℂ r :=
  exists_model_in.{1} hr hc

/-- A universal class for linear ribbon equivalence. -/
def ribbonClassOf : Classes.{1} n := Quotient.mk _ (exists_standard hr hc).choose

/-- A universal class for braided equivalence of modular categories. -/
def braidedClassOf : BraidedClasses.{1} n := Quotient.mk _ (exists_standard hr hc).choose

theorem ribbonClassOf_eq_iff :
    ribbonClassOf hr hc = ribbonClassOf hs hd ↔ IsRibbonEquivalent ℂ r.θ s.θ := by
  have a := (exists_standard hr hc).choose_spec
  have b := (exists_standard hs hd).choose_spec
  rw [ribbonClassOf,ribbonClassOf,Quotient.eq,
    ← RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ r s]
  exact ⟨fun h => a.symm.trans (RibbonStructure.EquivalentOver.trans h b),
    fun h => a.trans (h.trans b.symm)⟩

theorem braidedClassOf_eq_iff :
    braidedClassOf hr hc = braidedClassOf hs hd ↔ IsBraidedEquivalent ℂ C D := by
  obtain ⟨E,_⟩ := (exists_standard hr hc).choose_spec
  obtain ⟨F,_⟩ := (exists_standard hs hd).choose_spec
  rw [braidedClassOf,braidedClassOf,Quotient.eq,isBraidedEquivalent_iff_nonempty]
  exact ⟨fun ⟨G⟩ => ⟨E.symm.trans (G.trans F)⟩,fun ⟨G⟩ => ⟨E.trans (G.trans F.symm)⟩⟩

/-- Taking the canonical class does not change the class of an existing model. -/
@[simp] theorem ribbonClassOf_model (P : ModularRankModel.{1} n) :
    ribbonClassOf (r := P.twist) P.modular.modular
      ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _)) = Quotient.mk _ P :=
  Quotient.sound (exists_standard (r := P.twist) P.modular.modular
    ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _))).choose_spec

@[simp] theorem braidedClassOf_model (P : ModularRankModel.{1} n) :
    braidedClassOf (r := P.twist) P.modular.modular
      ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _)) = Quotient.mk _ P :=
  Quotient.sound ⟨(exists_standard (r := P.twist) P.modular.modular
    ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _))).choose_spec.choose⟩

/-- Resize the objects of a model, retaining a comparison of the ribbons. -/
def resize (P : ModularRankModel.{v} n) : ModularRankModel.{u} n :=
  (exists_model_in.{u} (r := P.twist) P.modular.modular
    ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _))).choose

theorem resize_equivalent (P : ModularRankModel.{v} n) :
    (resize.{u} P).twist.EquivalentOver ℂ P.twist :=
  (exists_model_in.{u} (r := P.twist) P.modular.modular
    ((Nat.card_congr P.numbering.symm).trans (Nat.card_fin _))).choose_spec

/-- The ribbon classification is independent of the object universe. -/
def classesResize (n : ℕ) : Classes.{u} n ≃ Classes.{v} n := by
  refine quotientEquivOfCover _ _ resize ?_ ?_
  · intro P Q
    have a := resize_equivalent.{v} P
    have b := resize_equivalent.{v} Q
    exact ⟨fun h => a.trans (RibbonStructure.EquivalentOver.trans h b.symm),
      fun h => a.symm.trans (RibbonStructure.EquivalentOver.trans h b)⟩
  · intro P
    exact ⟨resize.{u} P,(resize_equivalent.{v} _).trans (resize_equivalent.{u} P)⟩

/-- Resizing also preserves the quotient by braided equivalence alone. -/
def braidedClassesResize (n : ℕ) : BraidedClasses.{u} n ≃ BraidedClasses.{v} n := by
  refine quotientEquivOfCover _ _ resize ?_ ?_
  · intro P Q
    obtain ⟨a,_⟩ := resize_equivalent.{v} P
    obtain ⟨b,_⟩ := resize_equivalent.{v} Q
    exact ⟨fun ⟨E⟩ => ⟨a.trans (E.trans b.symm)⟩,fun ⟨E⟩ => ⟨a.symm.trans (E.trans b)⟩⟩
  · intro P
    exact ⟨resize.{u} P,⟨((resize_equivalent.{v} _).trans (resize_equivalent.{u} P)).choose⟩⟩

end CatLib.ModularRankModel
