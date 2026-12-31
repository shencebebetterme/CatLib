/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:02:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedDeletion
public import CatLib.FusionCategory.Frobenius.FiveBoundary

/-! # Retaining one strand for each active cut -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open ArtinBraid Disk Disk.Intervals Sphere BraidPadding Disk.Cuts
variable {n m a b i j k r : ℕ}

namespace Delete
open External External.Chord
variable {A : Finset ℕ}

def index (A : Finset ℕ) (z : Fin n) : ℕ := if z.val+1 ∈ A then 1 else 0

theorem count (ok : A ⊆ Finset.Icc 1 n) (t : ℕ) :
    (∑ z : Fin n, if z.val < t then index A z else 0) =
      (A.filter (· ≤ t)).card := by
  let U := Finset.univ.filter (fun z : Fin n => z.val < t ∧ z.val + 1 ∈ A)
  have e : (∑ z : Fin n, if z.val < t then index A z else 0) = U.card := by
    unfold U
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro z _
    simp [index,ite_and]
  rw [e]
  refine Finset.card_bij (fun i _ => i.val + 1) ?_ ?_ ?_
  · intro z m
    obtain ⟨u,v⟩ := (Finset.mem_filter.mp m).2
    exact Finset.mem_filter.mpr ⟨v,u⟩
  · intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  intro j m
  obtain ⟨v,d⟩ := Finset.mem_filter.mp m
  obtain ⟨l,h⟩ := Finset.mem_Icc.mp (ok v)
  refine ⟨⟨j-1,by omega⟩,?_,by simp; omega⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change j-1 < t; omega,
    by simpa [Nat.sub_add_cancel l]⟩

def mask (ok : A ⊆ Finset.Icc 1 n) : Mask n A.card where
  entry := index A
  le z := by unfold index; split <;> omega
  total := by
    have q := count ok n
    rw [Finset.filter_true_of_mem (fun i h => (Finset.mem_Icc.mp (ok h)).2)] at q
    simpa using q

variable (e : (Finset.Icc 1 A.card : Finset ℕ) ≃o A)
theorem ordered_count (ok : A ⊆ Finset.Icc 1 n) (i : Finset.Icc 1 A.card) :
    (mask ok).count (e i) = i.val := by
  have v := Finset.mem_Icc.mp i.property
  rw [Mask.count,mask]
  dsimp only
  rw [count ok]
  have m : (Finset.Icc 1 i.val).card = (A.filter (· ≤ (e i).val)).card := by
    let a (j : ℕ) (h : j ∈ Finset.Icc 1 i.val) : Finset.Icc 1 A.card :=
      ⟨j,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1,(Finset.mem_Icc.mp h).2.trans v.2⟩⟩
    refine Finset.card_bij (fun j h => (e (a j h)).val) ?_ ?_ ?_
    · intro j h
      exact Finset.mem_filter.mpr ⟨(e _).property,e.monotone
        (show a j h ≤ i from (Finset.mem_Icc.mp h).2)⟩
    · intro j hj k hk w
      exact congrArg Subtype.val (e.injective (show e (a j hj) = e (a k hk) from Subtype.ext w))
    intro j h
    obtain ⟨hj,l⟩ := Finset.mem_filter.mp h
    obtain ⟨k,d⟩ := e.surjective ⟨j,hj⟩
    have u : k ≤ i := e.le_iff_le.mp (by rw [d]; exact l)
    exact ⟨k.val,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp k.property).1,u⟩,congrArg Subtype.val d⟩
  rw [← m,Nat.card_Icc]
  omega

end Delete

end Association

end CatLib.Frobenius.Growth
