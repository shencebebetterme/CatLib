/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:32:54 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.NormalizerLift
public import CatLib.RepresentationTheory.Projective.ScalarDescent
public import Mathlib.Algebra.Squarefree.Basic

/-! # The squarefree case of the coprime normalizer theorem

A central chief section with a nondegenerate commutator form has
nontrivial square order. Scalar descent never introduces new factors
in the order of the nilpotent quotient.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

variable [Finite E] [IsAlgClosed k]

/-- The relative commutator criterion forces a square index. -/
theorem NoRegularCosets.isSquare (h : NoRegularCosets G A χ)
    (w : InvariantWeight G A χ) (order : (Nat.card G : k) ≠ 0) :
    IsSquare (A.relIndex G) := by
  let N := A.subgroupOf G
  have : N.Normal := (normal_subgroupOf_iff_le_normalizer w.le).mpr w.normal
  have ne : (Nat.card (G ⧸ N) : k) ≠ 0 := by
    obtain ⟨a, eq⟩ := N.index_dvd_card
    rw [index_eq_card] at eq
    intro z
    rw [eq, Nat.cast_mul, z, zero_mul] at order
    exact order rfl
  have t := isCentralType_of_subgroup_quotient (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N)
    (fun z => by rw [QuotientGroup.ker_mk']; exact Iff.rfl) w h ne
  exact t.card_isSquare

namespace CoprimeWeight
variable {K P : Subgroup E} {p : ℕ}

/-- A failure of the normalizer test would force a nontrivial
square divisor of the order of K/A. -/
theorem exists_square_divisor (d : CoprimeWeight G A K P χ p)
    (fail : ¬ NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ) :
    ∃ n : ℕ, 1 < n * n ∧ n * n ∣ A.relIndex K := by
  obtain ⟨D, U, L, T, ψ, e, au, lk, _, lt, full⟩ := d.exists_fully_ramified_failure fail
  have nil := e.nil
  obtain ⟨C, uc, cl, nc, cent, minimal⟩ :=
    exists_central_chief_section lt e.kg e.weight.normal e.normal
  have order : (Nat.card C : k) ≠ 0 := by
    obtain ⟨m, eq⟩ := card_dvd_of_le (cl.trans e.kg)
    intro z
    apply e.order
    rw [eq, Nat.cast_mul, z, zero_mul]
  obtain ⟨n, eq⟩ := (full C uc cl nc cent minimal).isSquare
    (e.weight.restrict uc.le (cl.trans e.kg)) order
  refine ⟨n, ?_, ?_⟩
  · rw [← eq]
    exact lt_of_le_of_ne (Nat.card_pos (α := C ⧸ U.subgroupOf C))
      (fun h => uc.not_ge (relIndex_eq_one.mp h.symm))
  · rw [← eq, ← relIndex_mul_relIndex A C K (au.trans uc.le) (cl.trans lk),
      ← relIndex_mul_relIndex A U C au uc.le]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- The normalizer assertion for squarefree nilpotent quotient. -/
theorem of_squarefree (d : CoprimeWeight G A K P χ p) (sq : Squarefree (A.relIndex K)) :
    NoRegularCosets (G ⊓ normalizer (P : Set E)) A χ := by
  by_contra fail
  obtain ⟨n, big, dvd⟩ := d.exists_square_divisor fail
  have eq := Nat.isUnit_iff.mp (sq n dvd)
  simp [eq] at big

end CoprimeWeight
end CatLib.ProjectiveRep
