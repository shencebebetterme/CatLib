/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:15:55 +08:00
-/
module

public import CatLib.Classification.Modular.WittTorsion
public import CatLib.FusionCategory.Witt.PointedLabelClasses

/-! # Finite-order labels in small ranks

There are sixteen residues in the Ising subgroup, two semions,
two metric groups of order three and two of order five.
These are the finite-order labels of the low-rank catalog itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory Witt Signature.Pointed WZW.Generation LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
local notation "p₂" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)
local notation "p₃" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "p₅" => (Subtype.mk 5 (by decide) : Nat.Primes)

/-- The two choices of orientation of a generator. -/
def oriented {A : Type*} [Neg A] (b : Bool) (x : A) : A :=
  if b then -x else x

/-- Ising indices, the two semions, the two primitive lines at three,
and the two quadratic forms on a cyclic group of order five. -/
abbrev FiniteLabel := ZMod 16 ⊕ Bool ⊕ Bool ⊕ Bool

namespace FiniteLabel

def coordinates : FiniteLabel → FiniteCoordinates
  | .inl n => ((n,0),0,0,0)
  | .inr (.inl b) => oriented b ((2,1),0,0,0)
  | .inr (.inr (.inl b)) => oriented b ((0,0),1,0,0)
  | .inr (.inr (.inr b)) => ((0,0),0,if b then 0 else 1,1)

def value (a : FiniteLabel) : WittGroup ℂ := (finiteCoordinates (coordinates a)).val

theorem card : Nat.card FiniteLabel = 22 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem mem (a : FiniteLabel) : value a ∈ finitePart := (finiteCoordinates _).property

@[simp] theorem ising (a : ZMod 16) : value (.inl a) = (SuperWitt.isingEquiv a).val := by
  simp [value,coordinates,SuperWitt.isingEquiv_val]

private theorem coordinates_oriented (b : Bool) (a : FiniteCoordinates) :
    (finiteCoordinates (oriented b a)).val = oriented b (finiteCoordinates a).val := by
  cases b
  · rfl
  exact congrArg Subtype.val (map_neg finiteCoordinates a)

@[simp] theorem semion (b : Bool) : value (.inr (.inl b)) = oriented b (primeLine p₂).val := by
  rw [value,coordinates,coordinates_oriented]
  congr 1
  simp [semionDifference,show (2 : ZMod 16).val = 2 by decide,show (1 : ZMod 2).val = 1 by decide]

@[simp] theorem three (b : Bool) :
    value (.inr (.inr (.inl b))) = oriented b (primeLine p₃).val := by
  rw [value,coordinates,coordinates_oriented]
  simp [show (1 : ZMod 4).val = 1 by decide]

@[simp] theorem five (b : Bool) :
    value (.inr (.inr (.inr b))) =
      (primeLine p₅).val + if b then 0 else (primary p₅).val := by
  cases b <;> simp [value,coordinates,add_comm,show (1 : ZMod 2).val = 1 by decide]

variable {x : WittGroup ℂ}

theorem of_ising (m : x ∈ isingSubgroup ℂ) : ∃ a, value a = x := by
  rw [← Fermionic.kernel_eq_isingSubgroup] at m
  obtain ⟨a,h⟩ := SuperWitt.isingEquiv.surjective ⟨x,m⟩
  exact ⟨.inl a,(ising a).trans (congrArg Subtype.val h)⟩

theorem of_two (p : Presents x 2) : ∃ b, oriented b (primeLine p₂).val = x := by
  obtain ⟨i,m,rfl⟩ := (presents_iff_row le_rfl (by decide)).mp p
  obtain ⟨a,rfl⟩ := wittRow_surjective i
  rw [Label.wittRow_rank] at m
  rw [Label.wittRow_value]
  obtain rfl|rfl := (by decide : ∀ y : Label, y.rank = 2 →
      y = ⟨.cyclicTwo,0⟩ ∨ y = ⟨.cyclicTwo,1⟩) a m
  · exact ⟨false,by rw [Label.semion];rfl⟩
  exact ⟨true,by rw [Label.reverse_semion];rfl⟩

theorem of_label (a : Label) : ∃ i, value i = a.witt.val := by
  rcases a with ⟨s,i⟩
  cases s with
  | cyclicTwo =>
    obtain ⟨b,h⟩ := of_two (Label.witt_presents ⟨.cyclicTwo,i⟩)
    exact ⟨.inr (.inl b),(semion b).trans h⟩
  | cyclicThree =>
    fin_cases i
    · exact ⟨.inr (.inr (.inl false)),
        (three false).trans (congrArg Subtype.val Label.cyclicThree_zero.symm)⟩
    exact ⟨.inr (.inr (.inl true)),(three true).trans Label.cyclicThree_one.symm⟩
  | cyclicFour => exact of_ising (ising_of_pointed_four (Label.witt_presents ⟨.cyclicFour,i⟩))
  | kleinFour => exact of_ising (ising_of_pointed_four (Label.witt_presents ⟨.kleinFour,i⟩))
  | cyclicFive =>
    fin_cases i
    · exact ⟨.inr (.inr (.inr false)),
        (five false).trans (congrArg Subtype.val Label.cyclicFive_zero.symm)⟩
    exact ⟨.inr (.inr (.inr true)),
      (five true).trans ((add_zero _).trans (congrArg Subtype.val Label.cyclicFive_one.symm))⟩

theorem of_pointed {X : Witt.Model ℂ} (p : IsPointedTensorCategory (C:=X.C))
    (lo : 2 ≤ Nat.card (SimpleClass X.C)) (hi : Nat.card (SimpleClass X.C) ≤ 5) :
    ∃ a, value a = classOf X := by
  let := PointedFusionCategory.ofExisting ℂ X.C p
  obtain ⟨a,e,_⟩ := braided_classification X.nd lo hi
  rw [← of_equivalence (X:=a.wittModel) (Y:=X) e.some]
  exact of_label a

end FiniteLabel
end CatLib.LowRankModular
