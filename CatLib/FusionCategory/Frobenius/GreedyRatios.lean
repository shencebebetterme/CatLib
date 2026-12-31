/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:59:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProjectiveRatios
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A basis of forms adapted to a projective chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open Module Submodule

variable {E k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def Chooses (i : Choice E) (a b : E) : Prop :=
  ∃ s : Block E, (i s).val = a ∧ b ∈ s.val

/-- Each form first occurs at a step in the flag. At that step the
pivot divides the comparison of every remaining form on the chart. -/
structure Flag (k : Type) [Field k] [Algebra k K] (x : E → K) (i : Choice E) (n : ℕ) where
  pivot : Fin (n+1) → E
  tier : E → Fin (n+1)
  span : ∀ a, x a ∈ Submodule.span k ((x ∘ pivot) '' Iic (tier a))
  selects : ∀ a, Chooses i (pivot (tier a)) a
  step : ∀ j : Fin n, Chooses i (pivot j.castSucc) (pivot j.succ)

namespace Greedy
variable (k) (x : E → K) (i : Choice E) [Nonempty E]

def outside (V : Submodule k K) : Set E := {a | x a ∉ V}

def pick (V : Submodule k K) : E :=
  if h : (outside k x V).Nonempty then (i ⟨_,h⟩).val else Classical.arbitrary E

def filtration : ℕ → Submodule k K
  | 0 => ⊥
  | m+1 => filtration m ⊔ span k {x (pick k x i (filtration m))}

def pivot (m : ℕ) : E := pick k x i (filtration k x i m)

theorem selected (m : ℕ) {a : E} (ha : x a ∉ filtration k x i m) :
    x (pivot k x i m) ∉ filtration k x i m ∧ Chooses i (pivot k x i m) a := by
  have h : (outside k x (filtration k x i m)).Nonempty := ⟨a,ha⟩
  rw [pivot,pick,dite_eq_left h]
  exact ⟨(i ⟨_,h⟩).2,_,rfl,ha⟩

theorem more (m : ℕ) : filtration k x i (m+1) =
    filtration k x i m ⊔ span k {x (pivot k x i m)} := by rw [filtration]; rfl

theorem mono : Monotone (filtration k x i) :=
  monotone_nat_of_le_succ fun m => by rw [more]; exact le_sup_left

theorem initial (m : ℕ) : filtration k x i m = span k ((x ∘ pivot k x i) '' Iio m) := by
  induction m with
  | zero => simp [filtration]
  | succ m ih =>
    rw [show Iio (m+1) = insert m (Iio m) by ext; simp,image_insert_eq,span_insert,
      ← ih,sup_comm,more]; rfl

theorem bound (m : ℕ) : finrank k (filtration k x i m) ≤ m := by
  let a := fun j : Fin m => x (pivot k x i j.val)
  have e : (x ∘ pivot k x i) '' Iio m = range a := by
    ext z
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,hj⟩,rfl⟩
    rintro ⟨j,rfl⟩
    exact ⟨_,j.2,rfl⟩
  rw [initial,e]
  exact (finrank_range_le_card (R := k) a).trans (Fintype.card_fin _).le

theorem sub (m : ℕ) : filtration k x i m ≤ span k (range x) := by
  rw [initial]
  exact span_mono fun _ ⟨_,_,eq⟩ => ⟨_,eq⟩

theorem pivot_new (rank : finrank k (span k (range x)) = n+1) (m : ℕ) (hm : m ≤ n) :
    x (pivot k x i m) ∉ filtration k x i m := by
  have h : ∃ a, x a ∉ filtration k x i m := by
    by_contra! all
    have e := le_antisymm (sub k x i m) (span_le.mpr (range_subset_iff.mpr all))
    have a := bound k x i m
    rw [e,rank] at a
    omega
  obtain ⟨a,ha⟩ := h
  exact (selected k x i m ha).1

variable [Finite E]

theorem full (rank : finrank k (span k (range x)) = n+1) :
    filtration k x i (n+1) = span k (range x) := by
  have : FiniteDimensional k (span k (range x)) :=
    FiniteDimensional.span_of_finite k (finite_range _)
  apply Submodule.eq_of_le_of_finrank_le (sub k x i _)
  rw [rank]
  suffices ∀ m ≤ n+1, m ≤ finrank k (filtration k x i m) from this _ le_rfl
  intro m hm
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have := Submodule.finiteDimensional_of_le (sub k x i (m+1))
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt (ih (by omega))
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (mono k x i (Nat.le_succ m)) fun eq => ?_
    apply pivot_new k x i rank m (by omega)
    rw [eq,more]
    exact Submodule.mem_sup_right (subset_span (mem_singleton _))


theorem first (rank : finrank k (span k (range x)) = n+1) (nz : ∀ a, x a ≠ 0) (a : E) :
    ∃ j : Fin (n+1), x a ∈ filtration k x i (j.val+1) ∧ x a ∉ filtration k x i j.val := by
  have ex : ∃ t, x a ∈ filtration k x i (t+1) :=
    ⟨n,by rw [full k x i rank]; exact subset_span (mem_range_self _)⟩
  refine ⟨⟨Nat.find ex,Nat.lt_succ_of_le (Nat.find_min' ex (m := n) ?_)⟩,Nat.find_spec ex,?_⟩
  · rw [full k x i rank]
    exact subset_span (mem_range_self _)
  change x a ∉ filtration k x i (Nat.find ex)
  cases e : Nat.find ex with
  | zero => simpa [filtration] using nz a
  | succ t => exact Nat.find_min ex (show t < Nat.find ex by omega)

theorem exists_flag (rank : finrank k (span k (range x)) = n+1) (nz : ∀ a, x a ≠ 0) :
    Nonempty (Flag k x i n) := by
  choose t h outside using first k x i rank nz
  refine ⟨fun j => pivot k x i j.val,t,fun a => ?_,
    fun a => (selected k x i _ (outside a)).2,fun j => ?_⟩
  · have z := h a
    rw [initial] at z
    refine span_mono ?_ z
    rintro _ ⟨j,hj,rfl⟩
    have u : j ≤ (t a).val := Nat.le_of_lt_succ hj
    exact ⟨⟨j,u.trans_lt (t a).isLt⟩,u,rfl⟩
  have z := pivot_new k x i rank (j.val+1) j.isLt
  exact (selected k x i j.val (a := pivot k x i (j.val+1))
    (fun m => z (mono k x i (Nat.le_succ _) m))).2

end Greedy

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
