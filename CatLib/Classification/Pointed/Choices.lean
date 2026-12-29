/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:20:23 +08:00
-/
module

public import CatLib.Classification.Pointed.Forget
public import CatLib.FusionCategory.Grothendieck.RealizationChoices

/-! # Braiding and ribbon choices on each tensor class

The two forgetful maps on equivalence classes are computed by the period
test and the projection to the first index. This describes all braidings
and ribbon structures on each fixed categorification up to autoequivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Shape
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (s : Shape)

abbrev TensorClass := Quotient (Realization.tensorSetoid.{1,0,0} ℂ s.rule.entry.laws)
abbrev BraidedClass := Quotient (BraidedRealization.braidedSetoid.{1,0,0} ℂ s.rule.entry.laws)
abbrev RibbonClass := Quotient (RibbonRealization.ribbonSetoid.{1,0,0} ℂ s.rule.entry.laws)

def braidedClasses : s.BraidedClass ≃ Fin s.braidedCount := s.all_braided_classified.labelsEquiv

def ribbonClasses : s.RibbonClass ≃ s.Signed := s.all_ribbon_classified.labelsEquiv

local notation "U" => BraidedRealization.forgetBraiding ℂ s.rule.entry.laws
local notation "V" => RibbonRealization.forgetRibbon ℂ s.rule.entry.laws

/-- Forget the braiding on actual classes by the period rule. -/
theorem tensorClasses_forget (q : s.BraidedClass) :
    s.tensorClasses ((U) q) = s.forgetIndex (s.braidedClasses q) := by
  induction q using Quotient.inductionOn with
  | _ P => exact s.forget_braiding P

/-- Forget the ribbon by keeping the row of its premetric form. -/
theorem braidedClasses_forget (q : s.RibbonClass) :
    s.braidedClasses ((V) q) = (s.ribbonClasses q).1 := by
  induction q using Quotient.inductionOn with
  | _ P => exact s.forget_ribbon P

def braidedFiber (x : s.TensorClass) :
    {q : s.BraidedClass // (U) q = x} ≃
      {i : Fin s.braidedCount // s.forgetIndex i = s.tensorClasses x} :=
  s.braidedClasses.subtypeEquiv fun q => by
    rw [← s.tensorClasses_forget, s.tensorClasses.injective.eq_iff]

def signedFiber (x : s.TensorClass) :
    {q : s.RibbonClass // (U) ((V) q) = x} ≃
      {a : s.Signed // s.forgetIndex a.1 = s.tensorClasses x} :=
  s.ribbonClasses.subtypeEquiv fun q => by
    rw [← s.braidedClasses_forget, ← s.tensorClasses_forget, s.tensorClasses.injective.eq_iff]

def ribbonFiber (x : s.BraidedClass) :
    {q : s.RibbonClass // (V) q = x} ≃ Fin (s.ribbonCount (s.braidedClasses x)) :=
  (s.ribbonClasses.subtypeEquiv (q := fun a => a.1 = s.braidedClasses x) fun q => by
    rw [← s.braidedClasses_forget, s.braidedClasses.injective.eq_iff]).trans
      (Equiv.sigmaSubtype (s.braidedClasses x))

/-- All possible braidings on a fixed tensor category modulo tensor autoequivalence. -/
def braidings (P : Realization.{1,0,0} ℂ s.rule.entry.laws) :
    Quotient P.braidingSetoid ≃
      {i : Fin s.braidedCount // s.forgetIndex i = (s.tensor_realization P).choose} :=
  P.braidingClasses.trans (s.braidedFiber (Quotient.mk _ P))

/-- All possible pairs of a braiding and a ribbon on that tensor category. -/
def ribbonChoices (P : Realization.{1,0,0} ℂ s.rule.entry.laws) :
    Quotient P.ribbonChoiceSetoid ≃
      {a : s.Signed // s.forgetIndex a.1 = (s.tensor_realization P).choose} :=
  P.ribbonChoiceClasses.trans (s.signedFiber (Quotient.mk _ P))

/-- With the braiding fixed, only the sign parameter remains. -/
def ribbons (P : BraidedRealization.{1,0,0} ℂ s.rule.entry.laws) :
    Quotient P.ribbonChoiceSetoid ≃ Fin (s.ribbonCount (s.braided_realization P).choose) :=
  P.ribbonChoiceClasses.trans (s.ribbonFiber (Quotient.mk _ P))

theorem card_ribbons (P : BraidedRealization.{1,0,0} ℂ s.rule.entry.laws) :
    Nat.card (Quotient P.ribbonChoiceSetoid) = s.ribbonCount (s.braided_realization P).choose :=
  (Nat.card_congr (s.ribbons P)).trans (Nat.card_fin _)

/-- Closed formula for the two numbers of lifts of a tensor class.
On the Klein group classes 0 and 2 have different sizes of stabilizers. -/
def liftCounts : (s : Shape) → Fin s.tensorCount → ℕ × ℕ
  | cyclicTwo => fun _ => (2,4)
  | cyclicThree | cyclicFive => fun i => if i.val = 0 then (3,3) else (0,0)
  | cyclicFour => fun i => if i.val % 2 = 0 then (4,8) else (0,0)
  | kleinFour => fun i => if i.val = 0 then (4,10) else if i.val = 2 then (6,20) else (0,0)

private theorem fiber_counts : ∀ i,
    (Fintype.card {j : Fin s.braidedCount // s.forgetIndex j = i},
     Fintype.card {a : s.Signed // s.forgetIndex a.1 = i}) = s.liftCounts i := by
  cases s <;> decide +kernel

theorem exact_choice_counts (P : Realization.{1,0,0} ℂ s.rule.entry.laws) :
    (Nat.card (Quotient P.braidingSetoid),Nat.card (Quotient P.ribbonChoiceSetoid)) =
      s.liftCounts (s.tensor_realization P).choose := by
  rw [Nat.card_congr (s.braidings P),Nat.card_congr (s.ribbonChoices P),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact s.fiber_counts _

/-- The same count with no classifying choice left, for each of the
sixteen explicit ordinary pointed tensor representatives. -/
theorem model_choice_counts (i : Fin s.tensorCount) :
    let P := TensorLabel.realization ⟨s,i⟩
    (Nat.card (Quotient P.braidingSetoid),Nat.card (Quotient P.ribbonChoiceSetoid)) =
      s.liftCounts i := by
  let a : TensorLabel := ⟨s,i⟩
  have hi := (s.tensor_realization a.realization).choose_spec.2 i ((a.tensor_iff_eq a).mpr rfl)
  exact (s.exact_choice_counts a.realization).trans (congrArg s.liftCounts hi.symm)

end CatLib.LowRankPointed.Shape
