/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:40:10 +08:00
-/
module

public import CatLib.Classification.Invariant
public import CatLib.NumberTheory.PrimitiveRootCount
public import CatLib.Classification.RankTwo.FibonacciModels
public import CatLib.FusionCategory.Grothendieck.RealizationClasses

/-! # The two tensor classes and four braided classes of the Fibonacci ring

The equivalence relations are those of the underlying categories, without
a chosen matching of labels. The invariant theorems give existence,
recognition and uniqueness on these quotients. The comparison theorems
for arbitrary universes are in `FibonacciTensor` and `FibonacciBraided`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory FusionCenter FusionTable Label
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "s₅" => (Real.sqrt 5 : ℂ)
local notation "d₊" => ((5 + s₅) / 2)
local notation "d₋" => ((5 - s₅) / 2)

abbrev TensorModel := Realization.{1,0,0} ℂ (RankTwo.table_laws 1)
abbrev BraidedModel := BraidedRealization.{1,0,0} ℂ (RankTwo.table_laws 1)
abbrev RibbonModel := RibbonRealization.{1,0,0} ℂ (RankTwo.table_laws 1)

abbrev tensorRel : Setoid TensorModel := Realization.tensorSetoid ℂ _
abbrev braidedRel : Setoid BraidedModel := BraidedRealization.braidedSetoid ℂ _
abbrev ribbonRel : Setoid RibbonModel := RibbonRealization.ribbonSetoid ℂ _

def numbering (M : TensorModel) : Numbering M.C := .ofTable M.labels M.table_eq

/-- Intrinsic dimension, independent of any choice of pivot. -/
def tensorInvariant (M : TensorModel) : ℂ := TensorCategory.globalDim ℂ M.C

/-- The unique ribbon structure of a braided model. -/
def canonicalRibbon (M : BraidedModel) : RibbonStructure M.C := (numbering M.toRealization).ribbon.some

/-- No twist is supplied as input in this invariant. -/
def braidedInvariant (M : BraidedModel) : ℂ := twistScalar ℂ (canonicalRibbon M) (M.labels 1)

def ribbonInvariant (M : RibbonModel) : ℂ := twistScalar ℂ M.ribbon (M.labels 1)

theorem braidedInvariant_forget (M : RibbonModel) :
    braidedInvariant M.toBraidedRealization = ribbonInvariant M := by
  unfold braidedInvariant ribbonInvariant
  rw [(numbering M.toRealization).uniqueRibbon.elim (canonicalRibbon _) M.ribbon]

/-- The concrete recoupling category with the conjugated F and R symbols. -/
def model (σ : ℂ →+* ℂ) : RibbonModel :=
  letI := Conjugate.rigid σ
  letI := FusionCategory.ofExisting ℂ (Conjugate.Category σ)
  .ofTable ℂ _ _ _ (Conjugate.table σ) (Conjugate.ribbon σ)

theorem model_twist (σ : ℂ →+* ℂ) : ribbonInvariant (model σ) = σ (twist tau : ℂ) := by
  let := Conjugate.rigid σ
  exact Conjugate.generator_twist σ

theorem model_dimension (σ : ℂ →+* ℂ) :
    tensorInvariant (model σ).toRealization = 2 + σ (dimension tau) := by
  let := Conjugate.rigid σ
  exact Conjugate.globalDim σ

theorem model_modular (σ : ℂ →+* ℂ) : (model σ).ribbon.IsModular ℂ := by
  let := Conjugate.rigid σ
  exact Conjugate.modular σ

/-- Each tensor class contains a concrete ribbon model. -/
theorem model_dimension_iff (z : ℂ) :
    z = d₊ ∨ z = d₋ ↔ ∃ σ : ℂ →+* ℂ, tensorInvariant (model σ).toRealization = z := by
  constructor
  · rintro (rfl|rfl)
    · refine ⟨RingHom.id ℂ,?_⟩
      rw [model_dimension,RingHom.id_apply,dimension_tau]
      push_cast
      ring
    · obtain ⟨σ,h⟩ := exists_yangLee
      let ρ := σ.toRingEquiv.toRingHom
      let := Conjugate.rigid ρ
      exact ⟨ρ,Conjugate.yangLee_globalDim ρ h⟩
  · rintro ⟨σ,rfl⟩
    exact (numbering (model σ).toRealization).globalDim_cases

theorem tensor_classification :
    ClassifiedBy tensorRel tensorInvariant (fun z => z = d₊ ∨ z = d₋) where
  exists_iff z := by
    constructor
    · intro h
      obtain ⟨σ,e⟩ := (model_dimension_iff z).mp h
      exact ⟨(model σ).toRealization,e⟩
    · rintro ⟨M,rfl⟩
      exact (numbering M).globalDim_cases
  equiv_iff M N := (Realization.tensorSetoid_iff M N).trans ((numbering M).tensor_iff (numbering N))

theorem ribbon_classification :
    ClassifiedBy ribbonRel ribbonInvariant (fun z => IsPrimitiveRoot z 5) where
  exists_iff z := by
    constructor
    · intro h
      obtain ⟨σ,e,_⟩ := exists_parameter h
      exact ⟨model σ.toRingEquiv.toRingHom,(model_twist _).trans e⟩
    · rintro ⟨M,rfl⟩
      exact (numbering M.toRealization).primitive M.ribbon
  equiv_iff M N := (RibbonRealization.ribbonSetoid_iff M N).trans
    ((numbering M.toRealization).ribbon_iff (numbering N.toRealization) M.ribbon N.ribbon)

theorem braided_classification :
    ClassifiedBy braidedRel braidedInvariant (fun z => IsPrimitiveRoot z 5) where
  exists_iff z := by
    constructor
    · intro h
      obtain ⟨M,e⟩ := (ribbon_classification.exists_iff z).mp h
      exact ⟨M.toBraidedRealization,(braidedInvariant_forget M).trans e⟩
    · rintro ⟨M,rfl⟩
      exact (numbering M.toRealization).primitive (canonicalRibbon M)
  equiv_iff M N := (BraidedRealization.braidedSetoid_iff M N).trans
    ((numbering M.toRealization).braided_iff (numbering N.toRealization) (canonicalRibbon M) (canonicalRibbon N))

theorem card_tensor : Nat.card (Quotient tensorRel) = 2 := by
  let S : Finset ℂ := {d₊,d₋}
  let e : {z : ℂ // z = d₊ ∨ z = d₋} ≃ S := Equiv.subtypeEquivRight (fun z => by simp [S])
  rw [Nat.card_congr tensor_classification.classesEquiv,Nat.card_congr e,
    Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Finset.card_pair dimensions_ne

theorem card_braided : Nat.card (Quotient braidedRel) = 4 :=
  (Nat.card_congr braided_classification.classesEquiv).trans
    ((Complex.natCard_isPrimitiveRoot 5).trans (by decide))

theorem card_ribbon : Nat.card (Quotient ribbonRel) = 4 :=
  (Nat.card_congr ribbon_classification.classesEquiv).trans
    ((Complex.natCard_isPrimitiveRoot 5).trans (by decide))

/-- Forgetting the twist is bijective on the equivalence classes. -/
def forgetRibbon : Quotient ribbonRel ≃ Quotient braidedRel :=
  ribbon_classification.classesEquiv.trans braided_classification.classesEquiv.symm

@[simp] theorem forgetRibbon_mk (M : RibbonModel) :
    forgetRibbon (Quotient.mk ribbonRel M) = Quotient.mk braidedRel M.toBraidedRealization := by
  apply braided_classification.classesEquiv.injective
  rw [forgetRibbon,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact Subtype.ext (braidedInvariant_forget M).symm

/-- The map from braided to tensor classes forgets the actual braiding. -/
def forgetBraiding : Quotient braidedRel → Quotient tensorRel :=
  Quotient.map BraidedRealization.toRealization fun M N h =>
    (Realization.tensorSetoid_iff _ _).mpr ((BraidedRealization.braidedSetoid_iff M N).mp h).isTensorEquivalent

theorem forgetBraiding_surjective : Function.Surjective forgetBraiding := by
  intro q
  induction q using Quotient.inductionOn with
  | _ M =>
    obtain ⟨σ,h⟩ := (model_dimension_iff _).mp (tensor_classification.allowed M)
    exact ⟨Quotient.mk braidedRel (model σ).toBraidedRealization,
      (tensor_classification.classOf_eq_iff _ _).mpr h⟩

def reverseModel (M : BraidedModel) : BraidedModel :=
  { M.toRealization with braiding := reverseBraiding M.C }

def reverseClass : Quotient braidedRel → Quotient braidedRel :=
  Quotient.map reverseModel fun _ _ ⟨e⟩ => ⟨e.reverse⟩

theorem reverse_ne (q : Quotient braidedRel) : q ≠ reverseClass q := by
  induction q using Quotient.inductionOn with
  | _ M =>
    let N := numbering M.toRealization
    exact fun h => not_braided_reverse N.rank N.nonpointed
      ((BraidedRealization.braidedSetoid_iff M (reverseModel M)).mp (Quotient.exact h))

/-- The two lifts of a tensor class differ by reversing the braiding. -/
theorem forgetBraiding_eq_iff (p q : Quotient braidedRel) :
    forgetBraiding p = forgetBraiding q ↔ p = q ∨ p = reverseClass q := by
  induction p, q using Quotient.inductionOn₂ with
  | _ M N =>
    change Quotient.mk tensorRel M.toRealization = Quotient.mk tensorRel N.toRealization ↔
      Quotient.mk braidedRel M = Quotient.mk braidedRel N ∨
      Quotient.mk braidedRel M = Quotient.mk braidedRel (reverseModel N)
    simp only [Quotient.eq,tensorRel,braidedRel,Realization.tensorSetoid_iff,
      BraidedRealization.braidedSetoid_iff]
    exact (numbering M.toRealization).tensor_iff_braided_or_reverse (numbering N.toRealization)

theorem card_braided_fiber (q : Quotient tensorRel) :
    Nat.card {p // forgetBraiding p = q} = 2 := by
  obtain ⟨r,rfl⟩ := forgetBraiding_surjective q
  let S : Finset (Quotient braidedRel) := {r,reverseClass r}
  let e : {p // forgetBraiding p = forgetBraiding r} ≃ S :=
    Equiv.subtypeEquivRight (fun p => by simp [S,forgetBraiding_eq_iff])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Finset.card_pair (reverse_ne r)

end CatLib.Fibonacci
