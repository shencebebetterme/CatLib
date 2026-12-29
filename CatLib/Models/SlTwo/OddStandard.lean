/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:11:07 +08:00
-/
module

public import CatLib.Models.SlTwo.OddLevels

/-! # Witt independence of the standard odd-level SU(2) models

The standard choice contributes one free generator at every odd level
at least three, independent even modulo the pointed and Ising subgroups.
Level one contributes exactly the semion of order eight, of order two
after superization.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.Odd
open CategoryTheory Witt Witt.PropertySProduct LowRankPointed OddWitt
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
local notation "P" => (pointedSubgroup ℂ ⊔ isingSubgroup ℂ)

abbrev even (n : ℕ) := evenWittModel (level_odd n)
abbrev semion (n : ℕ) := Two.value (semionIndex (Adjoint.level n))

theorem property (n : ℕ) : (even n).PropertyS :=
  even_propertyS (level_odd n) (level_pos n) (evenLabels _) (even_categoryTable _)

theorem order (n : ℕ) : addOrderOf (classOf (even n)) = 0 :=
  even_witt_order (level_odd n) (level_pos n) (evenLabels _) (even_categoryTable _)

theorem separated (i j : ℕ) (h : classOf (even i) = classOf (even j) ∨
    classOf (even i) = -classOf (even j)) : i = j := by
  obtain ⟨E,_,_,_⟩ := (TensorCategory.isTensorEquivalent_iff ℂ _ _).mp
    ((property i).tensor_of_eq_or_neg (property j) h)
  have e : Nat.card (SimpleClass (EvenPart (Adjoint.level i))) =
      Nat.card (SimpleClass (EvenPart (Adjoint.level j))) :=
    Nat.card_congr (SimpleClass.equivOfEquivalence E)
  rw [even_rank,even_rank] at e
  unfold Adjoint.level at e
  omega

theorem correction (n : ℕ) : semion n ∈ P := SemionLift.weak _

/-- The finitely supported linear combination of standard models. -/
abbrev classes := shift even semion

@[simp] theorem classes_of (i : ℕ) (m : ℤ) :
    classes (DirectSum.of _ i m) = m • classOf (wittModel (Adjoint.level i)) := by
  rw [classes,shift_of,odd_witt (level_odd i)]

theorem weak_iff (x : ⨁ _ : ℕ, ℤ) : classes x ∈ P ↔ x = 0 :=
  shift_weak_iff even semion property separated order correction x

/-- An integer combination that belongs to the weakly group-theoretical
subgroup has every coefficient zero. -/
theorem linear_relation (s : Finset ℕ) (c : ℕ → ℤ) :
    (∑ i ∈ s, c i • classOf (wittModel (Adjoint.level i))) ∈ P ↔ ∀ i ∈ s, c i = 0 := by
  let g (i : ℕ) := DirectSum.of (fun _ : ℕ => ℤ) i (c i)
  have e : classes (∑ i ∈ s, g i) = ∑ i ∈ s, c i • classOf (wittModel (Adjoint.level i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => classes_of _ _
  rw [← e,weak_iff]
  constructor
  · intro h i hi
    have q := congrArg (DirectSum.component ℤ ℕ (fun _ => ℤ) i) h
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at q
    · exact (DirectSum.of_eq_same (β:=fun _ => ℤ) i (c i)).symm.trans q
    exact fun j _ ne => DirectSum.of_eq_of_ne _ _ _ ne.symm
  exact fun h => Finset.sum_eq_zero fun i m => by simp [g,h i m]

abbrev free := classes.range

theorem free_le {H : AddSubgroup (WittGroup ℂ)} :
    free ≤ H ↔ ∀ n, classOf (wittModel (Adjoint.level n)) ∈ H := by
  rw [free,classes,shift_le]
  exact forall_congr' fun i => by rw [odd_witt (level_odd i)]

theorem disjoint : Disjoint free P :=
  shift_disjoint even semion property separated order correction

def freeCoordinates : (⨁ _ : ℕ, ℤ) ≃+ free :=
  shiftCoordinates even semion property separated order correction

def freeSuperCoordinates : (⨁ _ : ℕ, ℤ) ≃+ free.map (SuperWitt.baseChange ℂ) :=
  shiftSuperCoordinates even semion property separated order correction

def standard : AddSubgroup (WittGroup ℂ) :=
  ⨆ k : {k : ℕ // k % 2 = 1}, AddSubgroup.zmultiples (classOf (wittModel k.val))

theorem standard_eq : standard = SemionLift.withSemion free := by
  have e (H : AddSubgroup (WittGroup ℂ)) : standard ≤ H ↔ SemionLift.withSemion free ≤ H := by
    simp only [standard,iSup_le_iff,AddSubgroup.zmultiples_le,Subtype.forall,SemionLift.withSemion,
      sup_le_iff,free_le]
    rw [all_odd_iff (fun k => classOf (wittModel k) ∈ H),witt_one,Two.value_eq 0,ite_eq_left rfl]
    exact and_comm
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

def coordinates : ((⨁ _ : ℕ, ℤ) × ZMod 8) ≃+ standard :=
  (SemionLift.withSemionCoordinates freeCoordinates disjoint).trans
    (AddEquiv.addSubgroupCongr standard_eq.symm)

def superCoordinates : ((⨁ _ : ℕ, ℤ) × ZMod 2) ≃+ standard.map (SuperWitt.baseChange ℂ) :=
  (SemionLift.withSemionSuperCoordinates freeCoordinates disjoint).trans
    (AddEquiv.addSubgroupCongr (congrArg (AddSubgroup.map (SuperWitt.baseChange ℂ)) standard_eq.symm))

theorem standard_le_all : standard ≤ allOdd :=
  iSup_le fun i => (AddSubgroup.zmultiples_le.mpr (mem (standard_realizes i.val))).trans
    (le_iSup (fun k : {k : ℕ // k % 2 = 1} => subgroup k.val) i)

end CatLib.SlTwo.SU2.Odd
