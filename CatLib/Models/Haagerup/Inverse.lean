/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:21:52 +08:00
-/
module

public import CatLib.Models.Haagerup.Pentagon

/-! # Two-sided inverses for the complex Haagerup recouplings -/

@[expose] public section
namespace CatLib.Haagerup
open Coeff hiding L
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

noncomputable abbrev G := symbol true

def Inverse (a b c : Label) : Prop := ∀ d x y : Label,
  ((∑ z, F a b c d x z * G a b c d y z) =
    if x = y ∧ allows a b x ∧ allows x c d then 1 else 0) ∧
  ((∑ z, G a b c d z x * F a b c d z y) =
    if x = y ∧ allows b c x ∧ allows a x d then 1 else 0)

private def pair (x y : Entry) : R :=
  if x = .zero ∨ y = .zero then 0 else times (x.num false) (y.num true)

private theorem pair_value (x y : Entry) :
    value (pair x y) = value (x.num false) * value (y.num true) := by
  unfold pair
  split
  · next h => rcases h with rfl|rfl <;> simp [Entry.num]
  · rw [value_times]

private theorem cert : ∀ (i j k : Bool) (d x y : Label),
    let a := base i
    let b := base j
    let c := base k
    (total fun z => pair (entry a b c d x z) (entry a b c d y z)) =
      (if x = y ∧ allows a b x ∧ allows x c d then times six six else 0) ∧
    (total fun z => pair (entry a b c d z y) (entry a b c d z x)) =
      (if x = y ∧ allows b c x ∧ allows a x d then times six six else 0) := by
  decide +kernel

private theorem inverse_base (i j k : Bool) : Inverse (base i) (base j) (base k) := by
  intro d x y
  obtain ⟨h,g⟩ := cert i j k d x y
  constructor
  · have e := congrArg value h
    simp only [value_total,pair_value,apply_ite value,value_times,six_value,zero_value] at e
    simp_rw [F,G,symbol,num,div_mul_div_comm,← Finset.sum_div]
    rw [e]; split <;> norm_num
  · have e := congrArg value g
    simp only [value_total,pair_value,apply_ite value,value_times,six_value,zero_value] at e
    simp_rw [F,G,symbol,num,div_mul_div_comm,← Finset.sum_div]
    simp_rw [mul_comm (value (Entry.num true _))]
    rw [e]; split <;> norm_num

private theorem shifts : ∀ a b c : Label,
    allows (L a) b (L c) = allows a b c ∧
    allows a (Rg b) (Rg c) = allows a b c ∧
    allows (Rg a) (L.symm b) c = allows a b c := by decide +kernel

theorem Inverse.left {a b c : Label} (h : Inverse a b c) : Inverse (L a) b c := by
  intro d x y
  obtain ⟨d,rfl⟩ := L.surjective d
  have u := fun a b c => (shifts a b c).1
  constructor
  · obtain ⟨x,rfl⟩ := L.surjective x
    obtain ⟨y,rfl⟩ := L.surjective y
    simp only [F,G,slide_left,Equiv.apply_eq_iff_eq,u]
    exact (h d x y).1
  · rw [← Equiv.sum_comp L]
    simp only [F,G,slide_left,u]
    exact (h d x y).2

theorem Inverse.right {a b c : Label} (h : Inverse a b c) : Inverse a b (Rg c) := by
  intro d x y
  obtain ⟨d,rfl⟩ := Rg.surjective d
  have u := fun a b c => (shifts a b c).2.1
  constructor
  · rw [← Equiv.sum_comp Rg]
    simp only [F,G,slide_right,u]
    exact (h d x y).1
  · obtain ⟨x,rfl⟩ := Rg.surjective x
    obtain ⟨y,rfl⟩ := Rg.surjective y
    simp only [F,G,slide_right,Equiv.apply_eq_iff_eq,u]
    exact (h d x y).2

theorem Inverse.middle {a b c : Label} (h : Inverse a b c) : Inverse a (Rg b) (L.symm c) := by
  intro d x y
  have u := fun a b c => (shifts a b c).2.1
  have v := fun a b c => (shifts a b c).2.2
  constructor
  · obtain ⟨x,rfl⟩ := Rg.surjective x
    obtain ⟨y,rfl⟩ := Rg.surjective y
    simp only [F,G,slide_second,Equiv.apply_eq_iff_eq,u,v]
    exact (h d x y).1
  · rw [← Equiv.sum_comp Rg]
    simp only [F,G,slide_second,v]
    exact (h d x y).2

theorem inverse : ∀ a b c : Label, Inverse a b c := by
  refine by_shift false _ ?_ fun _ h b c => (h b c).left
  intro i
  refine by_shift true _ ?_ ?_
  · intro j
    exact by_shift true _ (inverse_base i j) fun _ h => h.right
  · intro _ h c
    simpa using (h (L c)).middle

end CatLib.Haagerup
