/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:18:47 +08:00
-/
module

public import CatLib.Models.Haagerup.Symbols

/-! # The Haagerup pentagons with outer labels 1 or ρ -/

@[expose] public section
namespace CatLib.Haagerup
open Coeff
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def base (b : Bool) : Label := if b then 3 else 0

def triple (a b c : Entry) : R :=
  if a = .zero ∨ b = .zero ∨ c = .zero then 0 else
  times (times (a.num false) (b.num false)) (c.num false)

theorem triple_value (a b c : Entry) :
    value (triple a b c) = value (a.num false) * value (b.num false) * value (c.num false) := by
  unfold triple
  split
  · next h => rcases h with rfl|rfl|rfl <;> simp [Entry.num]
  · rw [value_times,value_times]

def lhs (a b c d e x p z t : Label) : R :=
  total fun y => triple (entry a b c p x y) (entry a y d e p t) (entry b c d t y z)

def rhs (a b c d e x p z t : Label) : R :=
  triple .one (entry x c d e p z) (entry a b z e x t)

private theorem reduced : ∀ (a b c d : Bool) (x : Label), allows (base a) (base b) x →
    ∀ p : Label, allows x (base c) p → ∀ e : Label, allows p (base d) e →
    ∀ z : Label, allows (base c) (base d) z → ∀ t : Label, allows (base b) z t →
    allows (base a) t e →
    lhs (base a) (base b) (base c) (base d) e x p z t =
    rhs (base a) (base b) (base c) (base d) e x p z t := by
  decide +kernel

noncomputable abbrev F := symbol false

def Pentagon (a b c d : Label) : Prop :=
  ∀ e x p z t : Label, (∑ y, F a b c p x y * F a y d e p t * F b c d t y z) =
    F x c d e p z * F a b z e x t

theorem normalized (a b c d : Bool) : Pentagon (base a) (base b) (base c) (base d) := by
  intro e x p z t
  by_cases ok : allows (base a) (base b) x ∧ allows x (base c) p ∧ allows p (base d) e ∧
      allows (base c) (base d) z ∧ allows (base b) z t ∧ allows (base a) t e
  · obtain ⟨h,i,j,k,l,m⟩ := ok
    have eq := congrArg value (reduced a b c d x h p i e j z k t l m)
    simp only [lhs,rhs,value_total,triple_value,show Entry.num false .one = six from rfl,six_value] at eq
    simp_rw [F,symbol,div_mul_div_comm,← Finset.sum_div]
    unfold num
    rw [eq]
    ring
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hn
      obtain ⟨a₁,a₂⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨i,j,k,_⟩ := support a₁
      obtain ⟨h,_,l,m⟩ := support a₂
      exact ok ⟨h,i,j,k,l,m⟩
    · intro y _
      by_contra hn
      obtain ⟨a₁,a₂⟩ := mul_ne_zero_iff.mp hn
      obtain ⟨a₃,a₄⟩ := mul_ne_zero_iff.mp a₁
      obtain ⟨h,i,_⟩ := support a₃
      obtain ⟨_,j,_,m⟩ := support a₄
      obtain ⟨_,_,k,l⟩ := support a₂
      exact ok ⟨h,i,j,k,l,m⟩

end CatLib.Haagerup
