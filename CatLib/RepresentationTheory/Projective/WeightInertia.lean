/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:22:16 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.RegularOrbit
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Field

/-! # Change of central character at an inertia subgroup

An invariant character χ of A extends to a character φ of B.
The conjugation sum of a class function of weight φ on its stabilizer
is a class function of weight χ. Projection back to φ recovers the
original function multiplied by the orders of B and the stabilizer.
This gives one direction of the scalar Clifford correspondence.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

variable [Finite E]

/-- Inertia of an extension of the given character. -/
structure WeightInertia (G A : Subgroup E) (χ : E → kˣ)
    (J B : Subgroup E) (φ : E → kˣ) : Prop where
  base : InvariantWeight G A χ
  upper : InvariantWeight J B φ
  sub : A ≤ B
  le : J ≤ G
  normal : G ≤ normalizer (B : Set E)
  agree : ∀ a ∈ A, φ a = χ a
  stab : ∀ g ∈ G, (∀ a ∈ B, φ (conj g a) = φ a) → g ∈ J

namespace WeightInertia

variable (i : WeightInertia G A χ J B φ) {f : E → k} (hf : WeightFunction J B φ f)
include i

omit [Finite E] in
include hf in
/-- Extend by zero, then sum over conjugates. -/
theorem induced [Fintype G] : WeightFunction G A χ (fun x => ∑ g : G, f (conj g.val x)) := by
  constructor
  · intro x ne
    obtain ⟨g, _, ng⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    have mem := i.le (hf.support ng)
    have h := G.mul_mem (G.inv_mem g.property) (G.mul_mem mem g.property)
    simpa [conj_apply] using h
  · intro a ha x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    have ag := i.base.conj_mem g.property ha
    rw [map_mul, hf.left (i.sub ag), i.agree _ ag, i.base.invariant g.property ha]
  · intro t ht x
    simp only [← MulAut.mul_apply, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight (⟨t, ht⟩ : G)) (fun g : G => f (conj g.val x))

omit [Finite E] in
/-- A translate not stabilizing φ is orthogonal to φ. -/
theorem orthogonal [Fintype B] (g : E) (hg : g ∈ G) (ne : g ∉ J) :
    ∑ b : B, (φ b : k)⁻¹ * (φ (conj g b) : k) = 0 := by
  by_contra nz
  apply ne
  apply i.stab g hg
  intro a ha
  let r (b : B) := (φ b : k)⁻¹ * (φ (conj g b) : k)
  let c : B := ⟨a, ha⟩
  have mul (b : B) : r (c*b) = r c * r b := by
    dsimp only [r]
    rw [Subgroup.coe_mul]
    have mem {z : E} (hz : z ∈ B) : conj g z ∈ B :=
      (mem_normalizer_iff.mp (i.normal hg) z).mp hz
    rw [map_mul, i.upper.mul c.property b.property, i.upper.mul (mem c.property) (mem b.property),
      Units.val_mul, Units.val_mul, mul_inv, mul_mul_mul_comm]
  have eq : r c = 1 := by
    apply mul_right_cancel₀ nz
    change r c * (∑ b : B, r b) = 1 * (∑ b : B, r b)
    rw [one_mul, Finset.mul_sum]
    simp_rw [← mul]
    exact Equiv.sum_comp (Equiv.mulLeft c) r
  exact Units.ext (inv_mul_eq_one₀ (φ a).ne_zero |>.mp eq).symm

omit [Finite E] in
include hf in
/-- Evaluation after projection to the original character. -/
theorem projection [Fintype B] (g : E) (hg : g ∈ G) (x : E) [Decidable (g ∈ J)] :
    (∑ b : B, (φ b : k)⁻¹ * f (conj g (b.val * x))) =
      if g ∈ J then (Nat.card B : k) * f x else 0 := by
  by_cases h : g ∈ J
  · rw [ite_eq_left h]
    simp only [hf.invariant h, fun (b : B) => hf.left b.property x, ← mul_assoc,
      inv_mul_cancel₀ (Units.ne_zero _), one_mul]
    simp [Nat.card_eq_fintype_card]
  rw [ite_eq_right h, ← zero_mul (f (conj g x)), ← i.orthogonal g hg h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  have mem : conj g b ∈ B := (mem_normalizer_iff.mp (i.normal hg) _).mp b.property
  rw [map_mul, hf.left mem, mul_assoc]

omit [Finite E] in
include hf in
/-- Orthogonality of the different conjugate characters recovers the
original class function after induction and projection. -/
theorem recover [Fintype B] [Fintype G] (x : E) :
    (∑ b : B, (φ b : k)⁻¹ * ∑ g : G, f (conj g.val (b.val * x))) =
      (Nat.card J : k) * ((Nat.card B : k) * f x) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have card := Nat.card_congr (subgroupOfEquivOfLe i.le).toEquiv
  rw [← card]
  simp_rw [fun (g : G) => i.projection hf g g.property x]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter, mem_subgroupOf]

/-- The no-regular-coset condition descends from a group to the
stabilizer of a linear character over the invariant weight. -/
theorem noRegularCosets (h : NoRegularCosets G A χ) (order : (Nat.card G : k) ≠ 0) :
    NoRegularCosets J B φ := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite B
  intro x hx reg
  obtain ⟨f, hf, nz⟩ := reg.exists_weightFunction i.upper hx
  by_contra outside
  have vanish (b : B) : (∑ g : G, f (conj g.val (b.val * x))) = 0 := by
    by_contra ne
    have ind := i.induced hf
    have hit := i.sub (h _ (ind.support ne) (ind.regular ne))
    exact outside ((B.mul_mem_cancel_left b.property).mp hit)
  have pos (H : Subgroup E) (le : H ≤ G) : (Nat.card H : k) ≠ 0 := by
    obtain ⟨d, eq⟩ := card_dvd_of_le le
    intro z
    rw [eq, Nat.cast_mul, z, zero_mul] at order
    exact order rfl
  have eq := i.recover hf x
  simp only [vanish, mul_zero, Finset.sum_const_zero] at eq
  exact mul_ne_zero (pos J i.le) (mul_ne_zero (pos B (i.upper.le.trans i.le)) nz) eq.symm

end WeightInertia

end CatLib.ProjectiveRep