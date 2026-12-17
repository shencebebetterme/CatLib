/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:08:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketNormal

/-! # Numbering a cyclic interval from an arbitrary mark -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.ArcIndex
open scoped Classical
set_option maxHeartbeats 1200000

variable {S : Finset ℕ}

def pos (i : S) := ((S.orderIsoOfFin rfl).symm i).val

theorem below (i : S) : pos i < S.card := ((S.orderIsoOfFin rfl).symm i).isLt

theorem lt (i j : S) : i < j ↔ pos i < pos j :=
  (S.orderIsoOfFin rfl).symm.lt_iff_lt.symm

theorem le (i j : S) : i ≤ j ↔ pos i ≤ pos j :=
  (S.orderIsoOfFin rfl).symm.le_iff_le.symm

theorem eq (i j : S) : i = j ↔ pos i = pos j :=
  (show Function.Injective (pos (S := S)) from
    Fin.val_injective.comp (S.orderIsoOfFin rfl).symm.injective).eq_iff.symm

def idx (a i : S) := if a ≤ i then pos i - pos a else S.card - pos a + pos i

def point (a : S) (k : ℕ) : S :=
  S.orderIsoOfFin rfl ⟨(pos a + k) % S.card,Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt (below a))⟩

def segment (a : S) (k : ℕ) : Set S := {i | idx a i ≤ k}

theorem bound (a i : S) : idx a i < S.card := by
  have := below a
  have := below i
  simp only [idx,le]
  split <;> omega

@[simp] theorem start (a : S) : idx a a = 0 := by simp [idx]

theorem inj (a : S) : Function.Injective (idx a) := by
  intro i j
  have := below a
  have := below i
  have := below j
  simp only [idx,le,eq]
  split_ifs <;> omega

theorem at_point (a : S) {k : ℕ} (h : k < S.card) : idx a (point a k) = k := by
  have := below a
  have e : pos (point a k) = (pos a + k) % S.card :=
    congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply _)
  unfold idx
  simp only [le,e]
  by_cases u : pos a + k < S.card
  · rw [Nat.mod_eq_of_lt u]; split <;> omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  split <;> omega

@[simp] theorem full (a : S) : point a S.card = a := by
  apply (eq _ _).mpr
  change ((S.orderIsoOfFin rfl).symm ((S.orderIsoOfFin rfl) _)).val = _
  rw [OrderIso.symm_apply_apply]
  exact (Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt (below a))

theorem step (a : S) {k : ℕ} (h : k < S.card) (size : 2 ≤ S.card) :
    CyclicGap (point a k) (point a (k+1)) := by
  generalize e : point a k = i
  generalize f : point a (k+1) = j
  have hi : idx a i = k := e ▸ at_point a h
  have hj : idx a j = k+1 ∨ (k+1 = S.card ∧ j = a) := by
    rw [← f]
    rcases Nat.eq_or_lt_of_le h with t|t
    · exact .inr ⟨t,by rw [show k + 1 = S.card from t,full]⟩
    exact .inl (at_point a t)
  have := below i
  have := below j
  have := below a
  have t : pos j = pos i + 1 ∨ (pos i + 1 = S.card ∧ pos j = 0) := by
    simp only [idx,le,eq] at hi hj
    split_ifs at hi hj <;> omega
  rcases t with t|t
  · left
    exact ⟨(lt _ _).mpr (by omega),fun x => by rw [le,le]; omega⟩
  right
  exact ⟨(lt _ _).mpr (by omega),fun x => by have := below x; rw [le,le]; omega⟩

theorem ordered {a i j : S} (hi : 0 < idx a i) (hj : idx a i < idx a j) :
    (a < i ∧ i < j) ∨ (i < j ∧ j < a) ∨ (j < a ∧ a < i) := by
  have := below i
  have := below j
  have := below a
  simp only [idx,le,lt] at *
  split_ifs at hi hj <;> omega

theorem complement (a b : S) (h : a ≠ b) : idx a b + idx b a = S.card := by
  have := below a
  have := below b
  simp only [idx,le,ne_eq,eq] at h ⊢
  split_ifs <;> omega

theorem mem (a b i : S) (h : a < b) : idx a i ≤ idx a b ↔ a ≤ i ∧ i ≤ b := by
  have := below a
  have := below i
  have := below b
  simp only [idx,le,lt] at h ⊢
  split_ifs <;> omega

theorem wrap (a b i : S) (h : b < a) : idx a i ≤ idx a b ↔ i ≤ b ∨ a ≤ i := by
  have := below a
  have := below i
  have := below b
  simp only [idx,le,lt] at h ⊢
  split_ifs <;> omega

theorem other (a b i : S) (h : a ≠ b) :
    idx b i ≤ idx b a ↔ i = a ∨ idx a b ≤ idx a i := by
  have := below a
  have := below i
  have := below b
  simp only [idx,le,ne_eq,eq] at h ⊢
  split_ifs <;> omega

end CatLib.Frobenius.External.Chord.ArcIndex
