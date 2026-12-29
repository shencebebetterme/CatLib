/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:48:38 +08:00
-/
module

public import CatLib.Models.SlTwo.E8Scalars
public import CatLib.FusionCategory.FusionChannels.Algebra

/-! # Four summands of the level twenty-eight extension

The alternating signs on triples containing the simple current express
braided commutativity in the symmetric Racah gauge.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E8
open FusionChannels
set_option maxHeartbeats 1700000

inductive Summand where
  | o | a | b | j
  deriving DecidableEq
open Summand

def weight : Summand → Weight 28
  | o => 0
  | a => 10
  | b => 18
  | j => 28

def support : Finset (Weight 28) := {0,10,18,28}

theorem mem (i : Summand) : weight i ∈ support := by cases i <;> decide

theorem label {i : Weight 28} (h : i ∈ support) : ∃ t, i = weight t := by
  simp only [support, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨o,rfl⟩
  · exact ⟨a,rfl⟩
  · exact ⟨b,rfl⟩
  · exact ⟨j,rfl⟩

def decode (i : Weight 28) : Summand :=
  if i = 10 then a else if i = 18 then b else if i = 28 then j else o

theorem decode_weight (i : Summand) : decode (weight i) = i := by cases i <;> rfl

def coeff : Summand → Summand → Summand → ℂ
  | o,o,o | o,a,a | o,b,b | o,j,j | a,o,a | b,o,b | j,o,j
  | a,a,o | b,b,o | a,b,j | a,j,b | j,b,a => 1
  | j,j,o | b,a,j | b,j,a | j,a,b => -1
  | a,a,a => u
  | a,a,b | a,b,a | b,a,a => v
  | b,b,a | b,a,b | a,b,b => -u
  | b,b,b => -v
  | _,_,_ => 0

theorem allowed (i l t : Summand) (h : coeff i l t ≠ 0) :
    (channels 28).allows (weight i) (weight l) (weight t) := by
  cases i <;> cases l <;> cases t <;> first | decide | exact (h rfl).elim

/-- The multiplication supported on the four weights of the vacuum block. -/
def productData : (channels 28).Multiplication ℂ where
  supp := support
  vacuum := mem o
  m i l t := if i ∈ support ∧ l ∈ support ∧ t ∈ support then
    coeff (decode i) (decode l) (decode t) else 0
  support := by
    intro i l t h
    split at h
    · next h' =>
      obtain ⟨hi,hl,ht⟩ := h'
      refine ⟨hi,hl,ht,?_⟩
      obtain ⟨r,rfl⟩ := label hi
      obtain ⟨s,rfl⟩ := label hl
      obtain ⟨w,rfl⟩ := label ht
      simp only [decode_weight] at h
      exact allowed r s w h
    · contradiction
  left := by
    intro i hi
    obtain ⟨r,rfl⟩ := label hi
    cases r <;> rfl
  right := by
    intro i hi
    obtain ⟨r,rfl⟩ := label hi
    cases r <;> rfl

theorem on_weight (i l t : Summand) :
    productData.m (weight i) (weight l) (weight t) = coeff i l t := by
  simp [productData, mem, decode_weight]

theorem sum_support {R : Type} [AddCommMonoid R] (f : Weight 28 → R) :
    ∑ i ∈ productData.supp, f i = f (weight o) + (f (weight a) + (f (weight b) + f (weight j))) := by
  change (∑ i ∈ support, f i) = _
  rw [support, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rfl

theorem pairing (i : Weight 28) (hi : i ∈ productData.supp) :
    ∃ l, productData.m i l (channels 28).unit ≠ 0 := by
  obtain ⟨t,rfl⟩ := label hi
  use weight t
  change productData.m (weight t) (weight t) (weight o) ≠ 0
  rw [on_weight]
  cases t <;> simp [coeff]

private theorem half (i : Summand) : halfTwist 28 (weight i) = if i = o then 1 else -1 := by
  have e (n : ℕ) : Complex.exp ((n : ℂ) * (Real.pi * Complex.I)) = (-1:ℂ)^n := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  cases i
  · exact halfTwist_zero 28
  · rw [weight,halfTwist,ite_eq_right (by decide),← Complex.exp_pi_mul_I]
    congr 1
    norm_num
  · rw [weight,halfTwist,ite_eq_right (by decide),← show (-1:ℂ)^3 = -1 by norm_num,← e]
    congr 1
    norm_num
    ring
  · rw [weight,halfTwist,ite_eq_right (by decide),← show (-1:ℂ)^7 = -1 by norm_num,← e]
    congr 1
    norm_num
    ring

private theorem swap_on (i l t : Summand) :
    crossing 28 (weight i) (weight l) (weight t) * coeff l i t = coeff i l t := by
  cases i <;> cases l <;> cases t <;> simp only [coeff, mul_zero] <;>
    rw [crossing, ite_eq_left (by decide)] <;> simp only [half] <;> norm_num [weight]

theorem swap (i l t : Weight 28) :
    crossing 28 i l t * productData.m l i t = productData.m i l t := by
  by_cases h : i ∈ support ∧ l ∈ support ∧ t ∈ support
  · obtain ⟨r,rfl⟩ := label h.1
    obtain ⟨s,rfl⟩ := label h.2.1
    obtain ⟨w,rfl⟩ := label h.2.2
    rw [on_weight, on_weight, swap_on]
  have g : ¬ (l ∈ support ∧ i ∈ support ∧ t ∈ support) := fun e => h ⟨e.2.1,e.1,e.2.2⟩
  simp [productData,h,g]

end CatLib.SlTwo.SU2.E8
