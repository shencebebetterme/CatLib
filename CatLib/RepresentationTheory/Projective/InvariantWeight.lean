/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:20:19 +08:00
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Group

/-! # The central character test for full ramification

All subgroups live in the same ambient group E, so the normalizer and
inertia operations can be iterated without changing types. A linear
character is specified by its values on the indicated subgroup. Values
off that subgroup are never used. The commutator criterion is convenient
even after the subgroup ceases to be central.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

/-- A G-invariant linear character of the normal subgroup A. -/
structure InvariantWeight (G A : Subgroup E) (χ : E → kˣ) : Prop where
  le : A ≤ G
  normal : G ≤ normalizer (A : Set E)
  mul : ∀ {a b : E}, a ∈ A → b ∈ A → χ (a*b) = χ a * χ b
  invariant : ∀ {g a : E}, g ∈ G → a ∈ A → χ (conj g a) = χ a

/-- A coset is regular if its centralizer in the quotient acts
trivially on its lift evaluated at the character. -/
def RegularOver (G A : Subgroup E) (χ : E → kˣ) (x : E) : Prop :=
  ∀ t ∈ G, ⁅t, x⁆ ∈ A → χ ⁅t, x⁆ = 1

/-- The identity is the only regular coset. -/
def NoRegularCosets (G A : Subgroup E) (χ : E → kˣ) : Prop :=
  ∀ x ∈ G, RegularOver G A χ x → x ∈ A

namespace InvariantWeight
variable (w : InvariantWeight G A χ)
include w

theorem conj_mem {g a : E} (hg : g ∈ G) (ha : a ∈ A) : conj g a ∈ A :=
  (mem_normalizer_iff.mp (w.normal hg) a).mp ha

theorem one : χ 1 = 1 :=
  mul_left_cancel (show χ 1 * χ 1 = χ 1 * 1 by rw [← w.mul A.one_mem A.one_mem, mul_one, mul_one])

theorem inv {a : E} (ha : a ∈ A) : χ a⁻¹ = (χ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← w.mul (A.inv_mem ha) ha, inv_mul_cancel, w.one]

theorem restrict (lo : A ≤ J) (hi : J ≤ G) : InvariantWeight J A χ :=
  ⟨lo, hi.trans w.normal, w.mul, fun hg => w.invariant (hi hg)⟩

theorem commutator {g a : E} (hg : g ∈ G) (ha : a ∈ A) : χ ⁅g, a⁆ = 1 := by
  change χ (conj g a * a⁻¹) = 1
  rw [w.mul (w.conj_mem hg ha) (A.inv_mem ha), w.invariant hg ha, w.inv ha, mul_inv_cancel]

end InvariantWeight

/-- A conjugacy-invariant function on G with prescribed left
translations by A. The support condition makes induction a group sum. -/
structure WeightFunction (G A : Subgroup E) (χ : E → kˣ) (f : E → k) : Prop where
  support : ∀ {x : E}, f x ≠ 0 → x ∈ G
  left : ∀ {a : E}, a ∈ A → ∀ x, f (a*x) = (χ a : k) * f x
  invariant : ∀ {g : E}, g ∈ G → ∀ x, f (conj g x) = f x

/-- Such functions vanish off the regular cosets. -/
theorem WeightFunction.regular {f : E → k} (h : WeightFunction G A χ f) {x : E}
    (ne : f x ≠ 0) : RegularOver G A χ x := by
  intro t ht mem
  have eq := h.invariant ht x
  rw [conj_eq_commutatorElement_mul, h.left mem] at eq
  exact Units.ext (mul_right_cancel₀ ne (eq.trans (one_mul _).symm))

end CatLib.ProjectiveRep
