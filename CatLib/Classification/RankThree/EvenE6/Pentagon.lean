/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:54:40 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Coordinates

/-! # Sparse pentagon equations for the even E₆ fusion rules

The finite sums in the general pentagon have 24 terms on the long side
and two on the short side. We evaluate them in path order, skipping terms
whose support condition fails. Thus individual equations can be read by
definitional equality, without carrying the zero terms into the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6.Coordinates
open FusionMultiplicity
set_option maxHeartbeats 800000

def sumSlots (f : Slot → ℂ → ℂ) (u : ℂ) := f 0 (f 1 u)
def sumLabels (f : Label → ℂ → ℂ) (u : ℂ) := f 0 (f 1 (f 2 u))

def accumulate (s : Coordinates) (a b c : Entry) (u : ℂ) : ℂ :=
  if a = .zero ∨ b = .zero ∨ c = .zero then u
  else s.eval a * s.eval b * s.eval c + u

private theorem accumulate_eq (s : Coordinates) (a b c : Entry) (u : ℂ) :
    s.accumulate a b c u = s.eval a * s.eval b * s.eval c + u := by
  unfold accumulate
  split
  · rcases ‹_ ∨ _› with rfl|rfl|rfl <;> simp [eval]
  · rfl

/-- Long side of the pentagon from the left comb to the right comb. -/
def long (s : Coordinates) (a b c d e x p z t : Label) (i j k l m n : Slot) : ℂ :=
  sumLabels (fun q => sumSlots fun r => sumSlots fun u => sumSlots fun v =>
    s.accumulate (entry a b c p (x,i,j) (q,r,u)) (entry a q d e (p,u,k) (t,v,n))
      (entry b c d t (q,r,v) (z,l,m))) 0

def short (s : Coordinates) (a b c d e x p z t : Label) (i j k l m n : Slot) : ℂ :=
  sumSlots (fun g => s.accumulate (entry x c d e (p,j,k) (z,l,g))
    (entry a b z e (x,i,g) (t,m,n)) .one) 0

def Pentagon (s : Coordinates) : Prop :=
  ∀ a b c d e x p z t i j k l m n,
    s.long a b c d e x p z t i j k l m n = s.short a b c d e x p z t i j k l m n

theorem pentagon (R : Solution) : (coordinates R).Pentagon := by
  intro a b c d e x p z t i j k l m n
  have h := R.pentagon a b c d e x p z t i j k l m n
  simp only [FusionMultiplicity.Path,Fintype.sum_prod_type,Fin.sum_univ_three,Fin.sum_univ_two,
    add_assoc] at h
  simpa only [long,short,sumLabels,sumSlots,accumulate_eq,eval_entry,show
    (coordinates R).eval .one = 1 from rfl,mul_one,add_zero] using h

end CatLib.EvenE6.Coordinates
