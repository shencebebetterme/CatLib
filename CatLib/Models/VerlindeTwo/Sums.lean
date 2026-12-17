/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:19:02 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Blocks

/-! # Finite sums of Weyl modules

Use the disjoint union of the weight bases. Block inclusions and
projections split the identity before taking the trace quotient.
In particular no further additive completion of the quotient is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open Matrix CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SumBasis

variable {S : Type} [Fintype S] [DecidableEq S] (a : S → Weight) (k : Type) [Field k]

abbrev Index := Σ s, BasisIndex (a s)

def incl (s : S) : Matrix (Index a) (BasisIndex (a s)) k :=
  of fun x i => if x = ⟨s,i⟩ then 1 else 0

def proj (s : S) : Matrix (BasisIndex (a s)) (Index a) k := (incl a k s)ᵀ

theorem diagonal (s : S) : proj a k s * incl a k s = 1 := by
  ext i j
  simp [Matrix.mul_apply, proj, incl, one_apply, eq_comm]

theorem off {s t : S} (h : s ≠ t) : proj a k s * incl a k t = 0 := by
  ext i j
  simp [Matrix.mul_apply, proj, incl, h.symm]

theorem total : ∑ s, incl a k s * proj a k s = 1 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single s]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [proj, incl, one_apply, eq_comm]
      split <;> split <;> grind
    · intro r _ h
      simp [incl, Ne.symm h]
    simp
  · intro r _ e
    simp [Matrix.mul_apply, incl, Ne.symm e]
  simp

variable {k}

def assemble (m : ∀ s, Matrix (BasisIndex (a s)) (BasisIndex (a s)) k) :=
  ∑ s, incl a k s * m s * proj a k s

theorem assemble_incl (m : ∀ s, Matrix (BasisIndex (a s)) (BasisIndex (a s)) k) (s : S) :
    assemble a m * incl a k s = incl a k s * m s := by
  rw [assemble, Matrix.sum_mul, Finset.sum_eq_single s]
  · rw [Matrix.mul_assoc, diagonal, Matrix.mul_one]
  · intro t _ h
    rw [Matrix.mul_assoc, off a k h, Matrix.mul_zero]
  simp

theorem proj_assemble (m : ∀ s, Matrix (BasisIndex (a s)) (BasisIndex (a s)) k) (s : S) :
    proj a k s * assemble a m = m s * proj a k s := by
  rw [assemble, Matrix.mul_sum, Finset.sum_eq_single s]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal, Matrix.one_mul]
  · intro t _ h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, off a k h.symm, Matrix.zero_mul, Matrix.zero_mul]
  simp

variable {q : k} (hq : IsPrimitiveRoot q 8)

def operators : DividedOperators k (Index a) where
  ops g := assemble a fun s => action q (a s) g
  t d n := assemble a fun s => dividedPower hq (a s) d n
  wt x := basisWeight (a x.1) x.2

def directSum : Summand hq where
  I := Index a
  act := operators a hq
  presentation := {
    S := S
    J := fun s => BasisIndex (a s)
    moduleAt := fun s => dividedAction hq (a s)
    word := fun s => .single (a s)
    i := incl a k
    p := proj a k
    incl := fun s => by
      refine ⟨fun g => assemble_incl a (fun r => action q (a r) g) s,
        fun d n => assemble_incl a (fun r => dividedPower hq (a r) d n) s, ?_⟩
      intro x i h
      have e : x = ⟨s,i⟩ := by by_contra ne; simp [incl, ne] at h
      subst x
      rfl
    proj := fun s => by
      refine ⟨fun g => (proj_assemble a (fun r => action q (a r) g) s).symm,
        fun d n => (proj_assemble a (fun r => dividedPower hq (a r) d n) s).symm, ?_⟩
      intro i x h
      have e : x = ⟨s,i⟩ := by by_contra ne; simp [proj, incl, ne] at h
      subst x
      rfl
    total := total a k }

def inclusion (s : S) : alcove hq (a s) ⟶ directSum a hq :=
  ⟨incl a k s, (directSum a hq).presentation.incl s⟩

def projection (s : S) : directSum a hq ⟶ alcove hq (a s) :=
  ⟨proj a k s, (directSum a hq).presentation.proj s⟩

def bicone : Bicone (fun s => alcove hq (a s)) where
  pt := directSum a hq
  ι := inclusion a hq
  π := projection a hq
  ι_π s t := by
    by_cases h : s = t
    · subst t
      simp only [dite_true, eqToHom_refl]
      exact Subtype.ext (diagonal a k s)
    rw [dite_eq_right h]
    exact Subtype.ext (off a k (Ne.symm h))

def isBilimit : (bicone a hq).IsBilimit := by
  apply isBilimitOfTotal
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact total a k

end SumBasis
end CatLib.VerlindeTwo.Summand
