/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:27:00 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Realization
public import CatLib.Models.RepD10.TensorClassification
public import CatLib.FusionCategory.Grothendieck.MarkedClasses
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.NumberTheory.PrimitiveRootCount

/-! # Five marked and three unmarked tensor classes for the dihedral rule

The marked fifth root is an associator invariant, independent of the
braided twist parameter. All three braided classes lie over its trivial
value. The two nontrivial orbits of marked roots admit no braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD10
open CategoryTheory TensorCategory RankFour
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem Marking.ordinary_iff (Q : Marking C) :
    IsTensorEquivalent ℂ C RankFour.RepD10.Ordinary ↔ (Q.parameter : ℂ) = 1 := by
  have h := Q.tensor_iff_parameter repD10_ribbon.identification
  rw [Marking.untwisted repD10_ribbon.identification,inv_one,or_self] at h
  exact h

theorem Marking.braidable_iff (Q : Marking C) :
    Nonempty (BraidedCategory C) ↔ (Q.parameter : ℂ) = 1 := by
  refine ⟨fun ⟨_⟩ => Q.untwisted,fun h => ?_⟩
  obtain ⟨E,m,_,_⟩ := (isTensorEquivalent_iff _ _ _).mp (Q.ordinary_iff.mpr h)
  exact ⟨(exists_braidingChoice E.functor).choose⟩

theorem tensorModel_braidable_iff (z : Root) :
    Nonempty (BraidedCategory (TensorModel z)) ↔ (z : ℂ) = 1 := by
  rw [(tensorMarking z).braidable_iff,parameter_tensorMarking]

end CatLib.RepD10

namespace CatLib.RankFour.RepD10
open CategoryTheory FusionTable TensorCategory
open CatLib.RepD10 (Marking Root TensorModel tensorMarking parameter_tensorMarking)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

abbrev MarkedClass := Quotient (Realization.markedSetoid.{1,0} ℂ laws)

/-- The phase of the associator, with the order of the two doublets retained. -/
def markedParameter (P : Realization ℂ laws) : Root := Marking.parameter P.identification

/-- The phase of the associator up to the inversion induced by the transposition. -/
def tensorParameter (P : Realization ℂ laws) : Fin 3 :=
  ((exists_phase_iff _).mpr (markedParameter P).property).choose

theorem has_tensor_phase (P : Realization ℂ laws) :
    HasPhase (tensorParameter P) (markedParameter P) :=
  ((exists_phase_iff _).mpr (markedParameter P).property).choose_spec

def markedRepresentative (z : Root) : Realization.{1,0} ℂ laws :=
  ⟨TensorModel z,tensorMarking z⟩

def tensorRepresentative (t : Fin 3) : Realization.{1,0} ℂ laws :=
  markedRepresentative ⟨phase t,phase_fifth t⟩

theorem marked_classification :
    ClassifiedBy (Realization.markedSetoid.{1,0} ℂ laws) markedParameter (fun _ => True) where
  exists_iff z := ⟨fun _ => ⟨markedRepresentative z,parameter_tensorMarking z⟩,fun _ => True.intro⟩
  equiv_iff P Q := Marking.based_iff_parameter P.identification Q.identification

@[simp] theorem tensorParameter_representative (t : Fin 3) :
    tensorParameter (tensorRepresentative t) = t := by
  apply (has_tensor_phase _).unique
  exact .inl (congrArg Subtype.val (parameter_tensorMarking ⟨_,phase_fifth t⟩))

theorem tensor_classification :
    ClassifiedBy (Realization.tensorSetoid.{1,0} ℂ laws) tensorParameter (fun _ => True) where
  exists_iff t :=
    ⟨fun _ => ⟨tensorRepresentative t,tensorParameter_representative t⟩,fun _ => True.intro⟩
  equiv_iff P Q := (Realization.tensorSetoid_iff P Q).trans
    ((Marking.tensor_iff_parameter P.identification Q.identification).trans
      ((has_tensor_phase P).eq_iff (has_tensor_phase Q)).symm)

def markedClasses : MarkedClass ≃ Root :=
  marked_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

def tensorClasses : TensorClass ≃ Fin 3 :=
  tensor_classification.classesEquiv.trans (Equiv.subtypeUnivEquiv fun _ => True.intro)

theorem card_marked : Nat.card MarkedClass = 5 :=
  (Nat.card_congr markedClasses).trans (Complex.natCard_pow_eq 5 one_ne_zero)

theorem card_tensor : Nat.card TensorClass = 3 :=
  (Nat.card_congr tensorClasses).trans (Nat.card_fin _)

theorem forget_marking (x : MarkedClass) :
    HasPhase (tensorClasses (Realization.forgetMarking ℂ laws x)) (markedClasses x) := by
  induction x using Quotient.inductionOn with
  | _ P => exact has_tensor_phase P

theorem ordinary_tensor : tensorClasses ordinary = 0 :=
  (has_tensor_phase repD10_ribbon.toRealization).one_iff.mp
    (Marking.untwisted repD10_ribbon.identification)

theorem marked_forget_iff (x y : MarkedClass) :
    Realization.forgetMarking ℂ laws x = Realization.forgetMarking ℂ laws y ↔
      (markedClasses x : ℂ) = markedClasses y ∨ (markedClasses x : ℂ) = (markedClasses y : ℂ)⁻¹ :=
  tensorClasses.injective.eq_iff.symm.trans ((forget_marking x).eq_iff (forget_marking y))

private theorem card_phases (t : Fin 3) :
    Nat.card {z : Root // HasPhase t z} = if t = 0 then 1 else 2 := by
  split_ifs with h
  · subst t
    let z : {z : Root // HasPhase 0 z} := ⟨⟨1,one_pow _⟩,.inl phase_zero.symm⟩
    have e (x : {z : Root // HasPhase 0 z}) : x = z :=
      Subtype.ext (Subtype.ext (x.property.one_iff.mpr rfl))
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (e x).trans (e y).symm⟩,⟨z⟩⟩
  · have n : phase t ≠ (phase t)⁻¹ := fun eq => h ((phase_eq_inv _ _).mp eq).1
    let f : Bool → {z : Root // HasPhase t z} := fun b =>
      if b then ⟨⟨phase t,phase_fifth t⟩,.inl rfl⟩
      else ⟨⟨(phase t)⁻¹,by rw [inv_pow,phase_fifth,inv_one]⟩,.inr rfl⟩
    have inj : Function.Injective f := by
      intro b c e
      have d := congrArg (fun i => (i.val : ℂ)) e
      cases b <;> cases c
      · rfl
      · exact (n d.symm).elim
      · exact (n d).elim
      · rfl
    have sur : Function.Surjective f := by
      intro x
      rcases x.property with e|e
      · exact ⟨true,Subtype.ext (Subtype.ext e.symm)⟩
      · exact ⟨false,Subtype.ext (Subtype.ext e.symm)⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_eq_fintype_card]
    decide

/-- Only the ordinary tensor class identifies the two possible markings. -/
theorem card_marked_fiber (x : TensorClass) :
    Nat.card {y : MarkedClass // Realization.forgetMarking ℂ laws y = x} =
      if x = ordinary then 1 else 2 := by
  let e := markedClasses.subtypeEquiv
    (p := fun y => Realization.forgetMarking ℂ laws y = x)
    (q := fun z : Root => HasPhase (tensorClasses x) z)
    (fun y => by
      constructor
      · rintro rfl
        exact forget_marking y
      · intro h
        exact tensorClasses.injective ((forget_marking y).unique h))
  rw [Nat.card_congr e,card_phases,← ordinary_tensor]
  simp only [tensorClasses.injective.eq_iff]

theorem tensor_forget (x : BraidedClass) :
    tensorClasses (BraidedRealization.forgetBraiding ℂ laws x) = 0 := by
  rw [braided_forget,ordinary_tensor]

theorem card_nonbraidable :
    Nat.card {x : TensorClass // ¬ ∃ y : BraidedClass,
      BraidedRealization.forgetBraiding ℂ laws y = x} = 2 := by
  let e := tensorClasses.subtypeEquiv
    (p := fun x => ¬ ∃ y : BraidedClass, BraidedRealization.forgetBraiding ℂ laws y = x)
    (q := fun z => z ≠ 0)
    (fun x => by rw [braidable_iff,← ordinary_tensor,tensorClasses.injective.ne_iff])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]
  decide

theorem representative_braidable_iff (t : Fin 3) :
    Nonempty (BraidedCategory (tensorRepresentative t).C) ↔ t = 0 :=
  (CatLib.RepD10.tensorModel_braidable_iff ⟨phase t,phase_fifth t⟩).trans (phase_eq_one t)

theorem card_classes : Nat.card TensorClass = 3 ∧ Nat.card BraidedClass = 3 ∧
    Nat.card RibbonClass = 3 := ⟨card_tensor,card_braided,card_ribbon⟩

end CatLib.RankFour.RepD10
