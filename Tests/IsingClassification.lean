/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:21:38 +08:00
-/
import CatLib.Models.Ising.DataClassification
import CatLib.Models.Ising.Forgetful
import CatLib.Models.Ising.PrimeModels
import CatLib.Models.Ising.LevelTwoRibbons
import CatLib.Models.Ising.LevelTwoQuotients

/-! # Ising categorifications, signed modular data and the level-two comparison -/

open CategoryTheory CatLib CatLib.Ising CatLib.FusionTable CatLib.RibbonStructure
open CatLib.TensorCategory
noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

example : Nat.card TensorClass = 2 ∧ Nat.card BraidedClass = 8 ∧
    Nat.card RibbonClass = 16 := card_classes

local notation "I" => RankThree.table_laws RankThree.Model.ising

example (x : TensorClass) (y : BraidedClass) :
    Nat.card {z : BraidedClass // BraidedRealization.forgetBraiding ℂ I z = x} = 4 ∧
    Nat.card {z : RibbonClass // RibbonRealization.forgetRibbon ℂ I z = y} = 2 :=
  ⟨card_braided_fiber x, card_ribbon_fiber y⟩

example : Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} I)) = 8 ∧
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} I)) = 16 :=
  ⟨card_nondegenerate, card_modular⟩

section Tensor
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)
include Q

example : ∃! ε : ℤˣ, Q.BasedEquivalent (tensorMarking ε) := Q.existsUnique_based

example : Xor (IsTensorEquivalent ℂ C Ising.Category) (IsTensorEquivalent ℂ C (SlTwo.SU2 2)) :=
  Q.concrete_dichotomy

example : Nat.card (BraidedCategory C) = 4 ∧
    Nat.card (HalfBraiding (Q.indices 1).rep) = 4 ∧ Nat.card (RibbonChoices C) = 8 :=
  ⟨Q.card_braidings.1, Q.card_braidings.2, Q.card_ribbonChoices⟩

example (z : Charge) (hz : z.marking.sign = Q.sign) (b : Bool) :
    ∃! s : RibbonChoices C, letI := s.1
      EquivalentOver ℂ s.2 (z.numbering.ribbons b) :=
  Q.existsUnique_ribbonChoice z hz b
end Tensor

section Braided
variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D] (Q : Marking C) (R : Marking D)

include Q in
example : ∃! z : Charge, Nonempty (LinearBraidedEquivalence ℂ C z.model.C) :=
  Q.existsUnique_braided

include Q in
example (r : RibbonStructure C) : r.IsPrimeModular ℂ ∧
    ∃! p : Charge × Bool, EquivalentOver ℂ r (p.1.numbering.ribbons p.2) :=
  ⟨Q.prime r, Q.existsUnique_ribbon r⟩

include Q R in
example (r : RibbonStructure C) (s : RibbonStructure D) :
    IsRibbonEquivalent ℂ r.θ s.θ ↔ HaveSameModularData ℂ r.θ s.θ :=
  (equivalentOver_iff_isRibbonEquivalent ℂ r s).symm.trans (Q.ribbon_iff_data R r s)

example (E : LinearBraidedEquivalence ℂ C D) (r : RibbonStructure C) (s : RibbonStructure D) :
    PreservesTwist E.equiv.functor r.θ s.θ ↔ Q.ribbons.symm r = R.ribbons.symm s :=
  Q.map_twist_iff R E r s
end Braided

example (z : Charge) (b : Bool) :
    letI := (z.tyRibbon b).1
    EquivalentOver ℂ (z.tyRibbon b).2 (z.numbering.ribbons b) :=
  z.tyRibbon_equivalent b

example (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    Nonempty (LinearBraidedEquivalence ℂ (indexed a ha).model.C (indexed b hb).model.C) ↔
      a ≡ b [ZMOD 16] :=
  ((indexed a ha).braided_iff (indexed b hb)).trans (indexed_eq_iff ha hb)

example : IsTensorEquivalent ℂ (TensorModel 1) (TemperleyLieb.Completion 2) :=
  ((nativeMarking.based_iff _).mp native_tambaraYamagami).symm.trans native_completion

example : ¬ IsTensorEquivalent ℂ (TensorModel (-1)) (TemperleyLieb.Completion 2) := by
  intro h
  exact completion_not_levelTwo (h.symm.trans
    ((levelTwoMarking.based_iff _).mp levelTwo_tambaraYamagami).symm)

example : EquivalentOver ℂ SlTwo.LevelTwo.data.ribbon (chargeAt 1).ribbon :=
  parity_ribbon.trans levelTwo_ribbon

example (b c : Bool) :
    EquivalentOver ℂ (SlTwo.LevelTwo.data.signedRibbon _ (spinSign_sq b))
      ((SlTwo.SU2.data 2).signedRibbon _ (spinSign_sq c)) ↔ b = c :=
  recoupling_signed_iff _ _ b c

open QuantumSL2 in
example {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (2+2)) :
    letI := Weyl.tensorStable h
    (IsTensorEquivalent ℂ Ising.Category (Tilting.Quotient q) ↔
      q = -Weyl.principal 2 ∨ q = (-Weyl.principal 2)⁻¹) ∧
    (IsTensorEquivalent ℂ (SlTwo.SU2 2) (Tilting.Quotient q) ↔
      q = Weyl.principal 2 ∨ q = (Weyl.principal 2)⁻¹) :=
  ⟨native_tilting_iff h, levelTwo_tilting_iff h⟩
