/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:19:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TensorObject

/-! # Finite sums of arbitrary presented quantum modules

Use the disjoint union of the weight bases. Block inclusions and
projections split the identity before taking the trace quotient.
In particular no further additive completion of the quotient is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Generators.Summand
open Matrix CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SumBasis

variable {k : Type} [Field k] {G : Generators k} {S : Type} [Fintype S] [DecidableEq S]
    (a : S → Summand G)

abbrev Index := Σ s, (a s).I

def incl (s : S) : Matrix (Index a) ((a s).I) k :=
  of fun x i => if x = ⟨s,i⟩ then 1 else 0

def proj (s : S) : Matrix ((a s).I) (Index a) k := (incl a s)ᵀ

theorem diagonal (s : S) : proj a s * incl a s = 1 := by
  ext i j
  simp [Matrix.mul_apply, proj, incl, one_apply, eq_comm]

theorem off {s t : S} (h : s ≠ t) : proj a s * incl a t = 0 := by
  ext i j
  simp [Matrix.mul_apply, proj, incl, h.symm]

theorem total : ∑ s, incl a s * proj a s = 1 := by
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

def assemble (m : ∀ s, Matrix ((a s).I) ((a s).I) k) :=
  ∑ s, incl a s * m s * proj a s

theorem assemble_incl (m : ∀ s, Matrix ((a s).I) ((a s).I) k) (s : S) :
    assemble a m * incl a s = incl a s * m s := by
  rw [assemble, Matrix.sum_mul, Finset.sum_eq_single s]
  · rw [Matrix.mul_assoc, diagonal, Matrix.mul_one]
  · intro t _ h
    rw [Matrix.mul_assoc, off a h, Matrix.mul_zero]
  simp

theorem proj_assemble (m : ∀ s, Matrix ((a s).I) ((a s).I) k) (s : S) :
    proj a s * assemble a m = m s * proj a s := by
  rw [assemble, Matrix.mul_sum, Finset.sum_eq_single s]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal, Matrix.one_mul]
  · intro t _ h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, off a h.symm, Matrix.zero_mul, Matrix.zero_mul]
  simp

def operators : DividedOperators k (Index a) where
  ops g := assemble a fun s => (a s).act.ops g
  t d n := assemble a fun s => (a s).act.t d n
  wt x := (a x.1).act.wt x.2

theorem incl_intertwines (s : S) : DividedIntertwines (operators a) (a s).act (incl a s) := by
  refine ⟨fun g => assemble_incl a (fun r => (a r).act.ops g) s,
    fun d n => assemble_incl a (fun r => (a r).act.t d n) s, ?_⟩
  intro x i h
  have e : x = ⟨s,i⟩ := by by_contra ne; simp [incl, ne] at h
  subst x
  rfl

theorem proj_intertwines (s : S) : DividedIntertwines (a s).act (operators a) (proj a s) := by
  refine ⟨fun g => (proj_assemble a (fun r => (a r).act.ops g) s).symm,
    fun d n => (proj_assemble a (fun r => (a r).act.t d n) s).symm, ?_⟩
  intro i x h
  have e : x = ⟨s,i⟩ := by by_contra ne; simp [proj, incl, ne] at h
  subst x
  rfl

def directSum : Summand G where
  I := Index a
  act := operators a
  presentation := Envelope.flatten (fun s => (a s).presentation)
    (incl a) (proj a) (incl_intertwines a) (proj_intertwines a) (total a)

def inclusion (s : S) : a s ⟶ directSum a := ⟨incl a s, incl_intertwines a s⟩
def projection (s : S) : directSum a ⟶ a s := ⟨proj a s, proj_intertwines a s⟩

def bicone : Bicone a where
  pt := directSum a
  ι := inclusion a
  π := projection a
  ι_π s t := by
    by_cases h : s = t
    · subst t
      simp only [dite_true, eqToHom_refl]
      exact Subtype.ext (diagonal a s)
    rw [dite_eq_right h]
    exact Subtype.ext (off a (Ne.symm h))

def isBilimit : (bicone a).IsBilimit := by
  apply isBilimitOfTotal
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact total a

end SumBasis

instance {k : Type} [Field k] {G : Generators k} : HasFiniteBiproducts (Summand G) where
  out _ := ⟨fun f => HasBiproduct.mk ⟨SumBasis.bicone f, SumBasis.isBilimit f⟩⟩
end CatLib.QuantumSL2.Generators.Summand
