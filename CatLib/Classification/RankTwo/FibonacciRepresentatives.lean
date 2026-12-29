/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:55:27 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciClasses
public import CatLib.Classification.RankTwo.FibonacciBraidings

/-! # Explicit representatives for the Fibonacci fusion rule

Use the original Fibonacci category and the Yang–Lee category with
generator twists exp(4πi/5) and exp(2πi/5), respectively. Reversing
their braidings gives the remaining two ribbon categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory FusionCenter FusionTable
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "s₅" => (Real.sqrt 5 : ℂ)
local notation "d₊" => ((5 + s₅) / 2)
local notation "d₋" => ((5 - s₅) / 2)

/-- The standard Fibonacci category as a realization of the based ring. -/
def standardModel : RibbonModel :=
  .ofTable ℂ _ Category standard.label standard.table ribbon

/-- Fix the Yang–Lee orientation with twist exp(2πi/5). -/
def yangLeeModel : RibbonModel :=
  model exists_oriented_yangLee.choose.toRingEquiv.toRingHom

theorem standardModel_twist :
    ribbonInvariant standardModel = Complex.exp (4 * Real.pi * Complex.I / 5) :=
  standard_twist.trans twist_tau

theorem yangLeeModel_twist :
    ribbonInvariant yangLeeModel = Complex.exp (2 * Real.pi * Complex.I / 5) :=
  (model_twist _).trans exists_oriented_yangLee.choose_spec.2

theorem yangLeeModel_globalDim : tensorInvariant yangLeeModel.toRealization = d₋ := by
  let ρ := exists_oriented_yangLee.choose.toRingEquiv.toRingHom
  let := Conjugate.rigid ρ
  exact Conjugate.yangLee_globalDim ρ exists_oriented_yangLee.choose_spec.1

/-- The same numbered Grothendieck ring has distinct complex tensor realizations. -/
theorem yangLee_distinct :
    ¬ TensorCategory.IsTensorEquivalent ℂ Category yangLeeModel.C := by
  intro e
  exact dimensions_ne (standard_globalDim.symm.trans (e.globalDim_eq.trans yangLeeModel_globalDim))

theorem yangLee_not_pseudoUnitary : ¬ IsPseudoUnitary yangLeeModel.C :=
  fun h => yangLee_distinct (((numbering yangLeeModel.toRealization).pseudoUnitary_iff.mp h).symm)

/-- The tensor form is chosen first, independently of the orientation. -/
def basicModel (yangLee : Bool) : RibbonModel :=
  if yangLee then yangLeeModel else standardModel

theorem basicModel_dimension (yangLee : Bool) :
    tensorInvariant (basicModel yangLee).toRealization = if yangLee then d₋ else d₊ := by
  cases yangLee
  · exact standard_globalDim
  · exact yangLeeModel_globalDim

/-- Reversing the twist and the braiding leaves the same tensor product. -/
def oppositeModel (M : RibbonModel) : RibbonModel :=
  ⟨reverseModel M.toBraidedRealization,M.ribbon.reverse⟩

theorem oppositeModel_twist (M : RibbonModel) :
    ribbonInvariant (oppositeModel M) = (ribbonInvariant M)⁻¹ :=
  reverseRibbon_twist_over ℂ M.ribbon (M.labels 1)

/-- The two flags specify the Yang–Lee conjugation and braiding reversal. -/
def orientedModel (yangLee reversed : Bool) : RibbonModel :=
  if reversed then oppositeModel (basicModel yangLee) else basicModel yangLee

theorem orientedModel_twist (yangLee reversed : Bool) :
    ribbonInvariant (orientedModel yangLee reversed) =
      let t := Complex.exp ((if yangLee then 2 else 4) * Real.pi * Complex.I / 5)
      if reversed then t⁻¹ else t := by
  cases yangLee <;> cases reversed <;>
    simp [orientedModel,basicModel,oppositeModel_twist,standardModel_twist,yangLeeModel_twist]

/-- The two actual representatives index all tensor classes. -/
def tensorRepresentatives : Bool ≃ Quotient tensorRel :=
  Equiv.ofBijective (fun b => Quotient.mk tensorRel (basicModel b).toRealization) (by
    refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨?_,by rw [card_tensor]; simp⟩
    intro q
    induction q using Quotient.inductionOn with
    | _ M =>
      rcases tensor_classification.allowed M with d|d
      · exact ⟨false,(tensor_classification.classOf_eq_iff _ _).mpr
          ((basicModel_dimension false).trans d.symm)⟩
      · exact ⟨true,(tensor_classification.classOf_eq_iff _ _).mpr
          ((basicModel_dimension true).trans d.symm)⟩)

/-- Exactly one of the four concrete models represents each braided class. -/
def braidedRepresentatives : Bool × Bool ≃ Quotient braidedRel :=
  Equiv.ofBijective (fun i => Quotient.mk braidedRel (orientedModel i.1 i.2).toBraidedRealization) (by
    refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨?_,by rw [card_braided]; simp⟩
    intro q
    obtain ⟨b,h⟩ := tensorRepresentatives.surjective (forgetBraiding q)
    let p := Quotient.mk braidedRel (basicModel b).toBraidedRealization
    rcases (forgetBraiding_eq_iff q p).mp h.symm with e|e
    · exact ⟨(b,false),e.symm⟩
    · exact ⟨(b,true),e.symm⟩)

/-- Exactly one of the four concrete models represents each ribbon class. -/
def ribbonRepresentatives : Bool × Bool ≃ Quotient ribbonRel :=
  braidedRepresentatives.trans forgetRibbon.symm

theorem ribbonRepresentatives_apply (i : Bool × Bool) :
    ribbonRepresentatives i = Quotient.mk ribbonRel (orientedModel i.1 i.2) := by
  apply forgetRibbon.injective
  rw [ribbonRepresentatives, Equiv.trans_apply, Equiv.apply_symm_apply, forgetRibbon_mk]
  rfl

theorem unique_ribbon_representative (M : RibbonModel) :
    ∃! i : Bool × Bool,
      TensorCategory.IsRibbonEquivalent ℂ (orientedModel i.1 i.2).ribbon.θ M.ribbon.θ := by
  have h := ribbonRepresentatives.bijective.existsUnique (Quotient.mk ribbonRel M)
  simpa only [ribbonRepresentatives_apply,Quotient.eq,ribbonRel,RibbonRealization.ribbonSetoid_iff]
    using h

section Unbundled
universe v
variable {C : Type*} [CategoryTheory.Category.{v} C] [FusionCategory ℂ C]
  (rank : Nat.card (SimpleClass C) = 2) (np : ¬ IsPointedTensorCategory (C := C))
include rank np

/-- The tensor classification for an arbitrary nonpointed rank-two
category, including categories in larger universes. -/
theorem unique_tensor_form :
    ∃! b : Bool, TensorCategory.IsTensorEquivalent ℂ C (basicModel b).C := by
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci rank).mp np
  obtain ⟨M,e⟩ := (tensor_classification.exists_iff _).mp N.globalDim_cases
  have h := tensorRepresentatives.bijective.existsUnique (Quotient.mk tensorRel M)
  have f (b : Bool) : tensorRepresentatives b = Quotient.mk tensorRel M ↔
      TensorCategory.IsTensorEquivalent ℂ C (basicModel b).C := by
    rw [N.tensor_iff (numbering (basicModel b).toRealization),← e,eq_comm (a := tensorInvariant M)]
    exact tensor_classification.classOf_eq_iff _ _
  simpa only [f] using h

variable [BraidedCategory C]

/-- The ribbon classification with no prescribed numbering, realization
of the ring, pivot, positivity or modularity assumption. -/
theorem unique_ribbon_form (r : RibbonStructure C) :
    ∃! i : Bool × Bool,
      TensorCategory.IsRibbonEquivalent ℂ r.θ (orientedModel i.1 i.2).ribbon.θ := by
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci rank).mp np
  obtain ⟨M,e⟩ := (ribbon_classification.exists_iff _).mp (N.primitive r)
  have h := ribbonRepresentatives.bijective.existsUnique (Quotient.mk ribbonRel M)
  have f (i : Bool × Bool) : ribbonRepresentatives i = Quotient.mk ribbonRel M ↔
      TensorCategory.IsRibbonEquivalent ℂ r.θ (orientedModel i.1 i.2).ribbon.θ := by
    rw [ribbonRepresentatives_apply, ribbon_classification.classOf_eq_iff,
      N.ribbon_iff (numbering (orientedModel i.1 i.2).toRealization),← e]
    exact eq_comm
  simpa only [f] using h

/-- A braiding determines a unique one of the four oriented categories. -/
theorem unique_braided_form :
    ∃! i : Bool × Bool,
      TensorCategory.IsBraidedEquivalent ℂ C (orientedModel i.1 i.2).C := by
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci rank).mp np
  obtain ⟨r⟩ := N.ribbon
  simpa only [N.ribbon_iff_braided] using unique_ribbon_form rank np r

end Unbundled
end CatLib.Fibonacci
