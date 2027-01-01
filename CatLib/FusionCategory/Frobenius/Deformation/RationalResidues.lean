/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:03:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.SeparatedValues

/-! # Reduction of complex rational sums at a prime
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The same fraction in characteristic zero and in the prime field.
A denominator divisible by the coefficient prime is never allowed. -/
def RationalResidue (z : ℂ) (x : ZMod ℓ) : Prop :=
  ∃ d a : ℤ, (d : ZMod ℓ) ≠ 0 ∧ d * z = a ∧ d * x = a

namespace RationalResidue
variable {z w : ℂ} {x y : ZMod ℓ}

theorem unique (a : RationalResidue z x) (b : RationalResidue z y) : x = y := by
  obtain ⟨d,m,hd,p,q⟩ := a
  obtain ⟨e,n,he,r,s⟩ := b
  have t : e*m = d*n := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul,Int.cast_mul,← p,← r,mul_left_comm]
  apply mul_left_cancel₀ (mul_ne_zero he hd)
  rw [mul_assoc,q,mul_comm (e : ZMod ℓ) (d : ZMod ℓ),mul_assoc,s,← Int.cast_mul,t,Int.cast_mul]

theorem nat (n : ℕ) : RationalResidue n (n : ZMod ℓ) :=
  ⟨1,n,by simp,by simp,by simp⟩

theorem lift (x : ZMod ℓ) : RationalResidue (x.val : ℂ) x := by
  simpa using nat (ℓ := ℓ) x.val

theorem zero : RationalResidue 0 (0 : ZMod ℓ) := by simpa using nat (ℓ := ℓ) 0

theorem one : RationalResidue 1 (1 : ZMod ℓ) := by simpa using nat (ℓ := ℓ) 1

theorem add (a : RationalResidue z x) (b : RationalResidue w y) :
    RationalResidue (z+w) (x+y) := by
  obtain ⟨d,m,hd,p,q⟩ := a
  obtain ⟨e,n,he,r,s⟩ := b
  refine ⟨d*e,e*m+d*n,by rw [Int.cast_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · push_cast
    rw [← p,← r]
    ring
  · push_cast
    rw [← q,← s]
    ring

theorem mul (a : RationalResidue z x) (b : RationalResidue w y) :
    RationalResidue (z*w) (x*y) := by
  obtain ⟨d,m,hd,p,q⟩ := a
  obtain ⟨e,n,he,r,s⟩ := b
  refine ⟨d*e,m*n,by rw [Int.cast_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · rw [Int.cast_mul,Int.cast_mul,mul_mul_mul_comm,p,r]
  · rw [Int.cast_mul,Int.cast_mul,mul_mul_mul_comm,q,s]

theorem pow (a : RationalResidue z x) (n : ℕ) :
    RationalResidue (z^n) (x^n) := by
  induction n with
  | zero => simpa using one (ℓ := ℓ)
  | succ n h => simpa only [pow_succ] using h.mul a

theorem inv_nat {n : ℕ} (h : (n : ZMod ℓ) ≠ 0) :
    RationalResidue (n : ℂ)⁻¹ (n : ZMod ℓ)⁻¹ := by
  have hn : n ≠ 0 := fun e => h (by simp [e])
  exact ⟨n,1,by simpa,by simp [hn],by simp [h]⟩

theorem sum {I : Type} {f : I → ℂ} {g : I → ZMod ℓ}
    (s : Finset I) (h : ∀ i ∈ s, RationalResidue (f i) (g i)) :
    RationalResidue (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (ℓ := ℓ)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j m => h j (Finset.mem_insert_of_mem m))

end RationalResidue

end CatLib.Frobenius.Deformation
