/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:43:09 +08:00
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup

/-! # Exponent and order of an abelian chief section

Work with subgroups of a common finite group. The preimage of the
p-torsion of B/A is G-invariant. Cauchy's theorem makes it larger than A
as soon as p divides the index, and minimality then makes it all of B.
-/

public section

namespace CatLib

open Subgroup
open scoped commutatorElement

variable {E : Type*} [Group E] [Finite E] {A B G : Subgroup E}
    (ab : A ≤ B) (bg : B ≤ G) (na : G ≤ normalizer (A : Set E))
    (nb : G ≤ normalizer (B : Set E)) (comm : ⁅B, B⁆ ≤ A)
    (minimal : ∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C)

include ab bg na nb comm minimal

/-- For any prime divisor p of the order of an abelian chief section,
each element of that section is killed by p. -/
theorem chief_section_exponent_prime {p : ℕ} [hp : Fact p.Prime]
    (div : p ∣ A.relIndex B) : ∀ x ∈ B, x ^ p ∈ A := by
  have := normal_subgroupOf_of_le_normalizer (bg.trans na)
  let π := QuotientGroup.mk' (A.subgroupOf B)
  have ker (x : B) : π x = 1 ↔ (x : E) ∈ A := QuotientGroup.eq_one_iff x
  have power (x : B) : π x ^ p = 1 ↔ (x : E) ^ p ∈ A := by
    rw [← map_pow, ker, Subgroup.coe_pow]
  have commute (x y : B) : Commute (π x) (π y) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ker]
    exact comm (commutator_mem_commutator x.property y.property)
  let C : Subgroup E := {
    carrier := {x | x ∈ B ∧ x ^ p ∈ A}
    one_mem' := ⟨B.one_mem, by rw [one_pow]; exact A.one_mem⟩
    mul_mem' := by
      rintro x y ⟨hx, xp⟩ ⟨hy, yp⟩
      refine ⟨B.mul_mem hx hy, (power (⟨x, hx⟩ * ⟨y, hy⟩)).mp ?_⟩
      rw [map_mul, (commute _ _).mul_pow, (power ⟨x, hx⟩).mpr xp,
        (power ⟨y, hy⟩).mpr yp, one_mul]
    inv_mem' := by
      rintro x ⟨hx, xp⟩
      exact ⟨B.inv_mem hx, by rw [inv_pow]; exact A.inv_mem xp⟩ }
  have nc : G ≤ normalizer (C : Set E) := by
    refine le_normalizer_iff.mpr fun g hg c hc => ⟨le_normalizer_iff.mp nb g hg c hc.1, ?_⟩
    change MulAut.conj g c ^ p ∈ A
    rw [← map_pow]
    exact le_normalizer_iff.mp na g hg _ hc.2
  have ac : A < C := by
    refine lt_of_le_not_ge (fun x hx => ⟨ab hx, A.pow_mem hx _⟩) fun ca => ?_
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := B ⧸ A.subgroupOf B) p div
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (A.subgroupOf B) z
    change orderOf (π x) = p at hz
    have xp : π x ^ p = 1 := hz ▸ pow_orderOf_eq_one (π x)
    have eq := (ker x).mpr (ca ⟨x.property, (power x).mp xp⟩)
    rw [eq, orderOf_one] at hz
    exact hp.out.ne_one hz.symm
  exact fun x hx => (minimal C nc ac (fun _ hc => hc.1) hx).2

/-- An abelian chief section has prime-power order for each prime
dividing its order. -/
theorem chief_section_prime_power {p : ℕ} [Fact p.Prime]
    (div : p ∣ A.relIndex B) : ∃ n : ℕ, A.relIndex B = p ^ n := by
  have := normal_subgroupOf_of_le_normalizer (bg.trans na)
  have exp := chief_section_exponent_prime ab bg na nb comm minimal div
  apply (IsPGroup.iff_card (G := B ⧸ A.subgroupOf B) (p := p)).mp
  rintro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (A.subgroupOf B) z
  refine ⟨1, ?_⟩
  rw [pow_one, ← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (exp _ x.property)

/-- An abelian chief section of even order has exponent two. -/
theorem chief_section_exponent_two (even : 2 ∣ A.relIndex B) : ∀ x ∈ B, x ^ 2 ∈ A :=
  chief_section_exponent_prime ab bg na nb comm minimal even

/-- An abelian chief section of even order is a 2-group. -/
theorem chief_section_two_power (even : 2 ∣ A.relIndex B) :
    ∃ n : ℕ, A.relIndex B = 2 ^ n :=
  chief_section_prime_power ab bg na nb comm minimal even

end CatLib
