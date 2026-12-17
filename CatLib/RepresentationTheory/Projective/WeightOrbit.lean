/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:24:26 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightProjection

/-! # Recovering a weighted class function from its translates

Average the character projections over G. For b in B outside A the
centralizer of its image in G/A acts on the weight by a nontrivial
scalar. The orbit sum is therefore zero. On A all weights agree.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
open Subgroup MulAut
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A B J : Subgroup E} {χ φ : E → kˣ}

namespace WeightInertia

variable (i : WeightInertia G A χ J B φ)
    (sep : ∀ b ∈ B, RegularOver G A χ b → b ∈ A)
include i sep

/-- Cancellation of the conjugate weights outside A. -/
theorem orbit_cancel [Fintype G] (b : E) (hb : b ∈ B) (out : b ∉ A) :
    ∑ g : G, (φ (conj g.val b) : k)⁻¹ = 0 := by
  by_contra ne
  apply out
  apply sep b hb
  intro t ht mem
  let r (g : G) := (φ (conj g.val b) : k)⁻¹
  have eq (g : G) : r (g * (⟨t,ht⟩ : G)) = (χ ⁅t,b⁆ : k)⁻¹ * r g := by
    have hit := i.base.conj_mem g.property mem
    have cb : conj g.val b ∈ B := (mem_normalizer_iff.mp (i.normal g.property) _).mp hb
    dsimp only [r]
    rw [Subgroup.coe_mul, map_mul, MulAut.mul_apply, conj_eq_commutatorElement_mul (g₁ := t) (g₂ := b),
      map_mul, i.upper.mul (i.sub hit) cb, i.agree _ hit,
      i.base.invariant g.property mem, Units.val_mul, mul_inv]
  have one : (χ ⁅t,b⁆ : k)⁻¹ = 1 := by
    apply mul_right_cancel₀ ne
    change _ * (∑ g : G, r g) = 1 * (∑ g : G, r g)
    rw [one_mul, Finset.mul_sum]
    simp_rw [← eq]
    exact Equiv.sum_comp (Equiv.mulRight (⟨t, ht⟩ : G)) r
  exact Units.ext (inv_eq_one.mp one)

/-- Summing the projections over the conjugates of the character
gives a nonzero multiple of the input function in good characteristic. -/
theorem orbit_recover [Fintype G] [Fintype B] {f : E → k} (hf : WeightFunction G A χ f)
    (x : E) :
    (∑ g : G, ∑ b : B, (φ (conj g.val b) : k)⁻¹ * f (b.val * x)) =
      (Nat.card A : k) * ((Nat.card G : k) * f x) := by
  classical
  have eval (b : B) : (∑ g : G, (φ (conj g.val b) : k)⁻¹ * f (b.val * x)) =
      if b.val ∈ A then (Nat.card G : k) * f x else 0 := by
    by_cases ha : b.val ∈ A
    · rw [ite_eq_left ha]
      have same (g : G) : φ (conj g.val b) = χ b :=
        (i.agree _ (i.base.conj_mem g.property ha)).trans (i.base.invariant g.property ha)
      simp only [same, hf.left ha, inv_mul_cancel_left₀ (χ _).ne_zero]
      simp [Nat.card_eq_fintype_card]
    rw [ite_eq_right ha, ← Finset.sum_mul, i.orbit_cancel sep _ b.property ha, zero_mul]
  rw [Finset.sum_comm, ← Nat.card_congr (subgroupOfEquivOfLe i.sub).toEquiv]
  simp_rw [eval]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter, mem_subgroupOf]

omit sep in
/-- Invariance identifies each conjugate projection with the original
projection evaluated at a conjugate point. -/
theorem orbit_project [Fintype B] {f : E → k} (hf : WeightFunction G A χ f)
    (g : G) (x : E) :
    (∑ b : B, (φ (conj g.val b) : k)⁻¹ * f (b.val * x)) =
      ∑ b : B, (φ b : k)⁻¹ * f (b.val * conj g.val x) := by
  let e : B ≃ B := {
    toFun b := ⟨conj g.val b, (mem_normalizer_iff.mp (i.normal g.property) _).mp b.property⟩
    invFun b := ⟨conj g.val⁻¹ b,
      (mem_normalizer_iff.mp (i.normal (G.inv_mem g.property)) _).mp b.property⟩
    left_inv b := Subtype.ext (by simp [mul_assoc])
    right_inv b := Subtype.ext (by simp [mul_assoc]) }
  apply Fintype.sum_equiv e
  intro b
  change _ = (φ (conj g.val b) : k)⁻¹ * f (conj g.val b * conj g.val x)
  rw [← map_mul, hf.invariant g.property]

/-- The scalar Clifford correspondence. The separate test on B
is necessary because all its elements represent the identity modulo B. -/
theorem of_noRegularCosets [Finite E] (h : NoRegularCosets J B φ)
    (order : (Nat.card G : k) ≠ 0) : NoRegularCosets G A χ := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite B
  intro x hx reg
  apply sep _ _ reg
  by_contra out
  obtain ⟨f, hf, nz⟩ := reg.exists_weightFunction i.base hx
  have proj := i.weightProjection hf
  have vanish (g : G) : (∑ b : B, (φ (conj g.val b) : k)⁻¹ * f (b.val * x)) = 0 := by
    rw [i.orbit_project hf]
    by_contra ne
    have mem := h _ (proj.support ne) (proj.regular ne)
    exact out ((mem_normalizer_iff.mp (i.normal g.property) x).mpr mem)
  have pos : (Nat.card A : k) ≠ 0 := by
    obtain ⟨d, eq⟩ := card_dvd_of_le i.base.le
    intro z
    rw [eq, Nat.cast_mul, z, zero_mul] at order
    exact order rfl
  have eq := i.orbit_recover sep hf x
  simp only [vanish, Finset.sum_const_zero] at eq
  exact mul_ne_zero pos (mul_ne_zero order nz) eq.symm

omit sep in
/-- Full ramification splits into a test on the intermediate subgroup
and the same regularity problem on the inertia quotient. -/
theorem noRegularCosets_iff [Finite E] (order : (Nat.card G : k) ≠ 0) :
    NoRegularCosets G A χ ↔
      (∀ b ∈ B, RegularOver G A χ b → b ∈ A) ∧ NoRegularCosets J B φ := by
  constructor
  · exact fun h => ⟨fun b hb => h b (i.le (i.upper.le hb)), i.noRegularCosets h order⟩
  · exact fun ⟨test, h⟩ => i.of_noRegularCosets test h order

end WeightInertia

end CatLib.ProjectiveRep
