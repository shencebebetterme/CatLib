/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:45:52 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.WeightComplement
public import Mathlib.GroupTheory.PGroup

/-! # Detecting full ramification on minimal normal sections

On an abelian section K/A the regular cosets form the radical of the
commutator pairing. This radical is G-invariant. A nontrivial radical
would contain a minimal normal section on which the pairing is trivial.
-/

public section
namespace CatLib.ProjectiveRep.InvariantWeight
open Subgroup
open scoped commutatorElement

variable {E k : Type*} [Group E] [Field k] {G A K : Subgroup E} {χ : E → kˣ}

/-- For an abelian section the radical consists of the regular cosets. -/
theorem mem_radical_iff (w : InvariantWeight G A χ) (kg : K ≤ G) (ab : ⁅K,K⁆ ≤ A)
    {x : E} : x ∈ w.orthogonal kg kg ab ↔ x ∈ K ∧ RegularOver K A χ x := by
  rw [w.mem_orthogonal]
  apply and_congr_right
  intro hx
  constructor
  · intro h y hy _
    have m := ab (commutator_mem_commutator hx hy)
    rw [← commutatorElement_inv x y, w.inv m, h y hy, inv_one]
  · intro h y hy
    have m := ab (commutator_mem_commutator hy hx)
    rw [← commutatorElement_inv y x, w.inv m, h y hy m, inv_one]

/-- Full ramification on every minimal G-normal section inside K/A
forces full ramification on all of K/A. -/
theorem full_of_minimal (w : InvariantWeight G A χ) [Finite E] (ak : A ≤ K) (kg : K ≤ G)
    (nk : G ≤ normalizer (K : Set E)) (ab : ⁅K,K⁆ ≤ A)
    (full : ∀ B : Subgroup E, A < B → B ≤ K → G ≤ normalizer (B : Set E) →
      (∀ C : Subgroup E, G ≤ normalizer (C : Set E) → A < C → C ≤ B → B ≤ C) →
      NoRegularCosets B A χ) : NoRegularCosets K A χ := by
  let R := w.orthogonal kg kg ab
  have ar : A ≤ R := by
    intro x hx
    exact (w.mem_radical_iff kg ab).mpr ⟨ak hx, fun _ hy _ => w.commutator (kg hy) hx⟩
  have rk : R ≤ K := map_subtype_le _
  have nr := w.normalizes_orthogonal kg kg ab nk nk
  suffices R ≤ A from fun x hx reg => this ((w.mem_radical_iff kg ab).mpr ⟨hx, reg⟩)
  by_contra ne
  obtain ⟨B, ⟨nb, lt, br⟩, hmin⟩ :=
    (Set.toFinite {B : Subgroup E | G ≤ normalizer (B : Set E) ∧ A < B ∧ B ≤ R}).exists_minimal
      ⟨R, nr, lt_of_le_not_ge ar ne, le_rfl⟩
  have h := full B lt (br.trans rk) nb
    (fun _ nc ac cb => hmin ⟨nc, ac, cb.trans br⟩ cb)
  apply lt.not_ge
  intro x hx
  apply h x hx
  intro y hy _
  exact ((w.mem_orthogonal kg kg ab).mp (br hy)).2 x (rk (br hx))

variable [Finite E] {p : ℕ}

/-- A section of exponent dividing a prime p has p-power index. -/
theorem relIndex_pow_of_exponent (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G)
    (hp : p.Prime) (exp : ∀ x ∈ K, x ^ p ∈ A) : ∃ n : ℕ, A.relIndex K = p ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  have : (A.subgroupOf K).Normal :=
    (normal_subgroupOf_iff_le_normalizer ak).mpr (kg.trans w.normal)
  have pg : IsPGroup p (K ⧸ A.subgroupOf K) := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (A.subgroupOf K) z
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (exp x x.property)
  exact pg.exists_card_eq

/-- When the section has square order, the exponent of p is even. -/
theorem relIndex_even_pow_of_exponent (w : InvariantWeight G A χ) (ak : A ≤ K) (kg : K ≤ G)
    (hp : p.Prime) (exp : ∀ x ∈ K, x ^ p ∈ A) (sq : IsSquare (A.relIndex K)) :
    ∃ n : ℕ, A.relIndex K = p ^ (2*n) := by
  obtain ⟨r, hr⟩ := w.relIndex_pow_of_exponent ak kg hp exp
  obtain ⟨m, hm⟩ := sq
  have dvd : m ∣ p ^ r := by rw [← hr, hm]; exact dvd_mul_right _ _
  obtain ⟨n, _, e⟩ := (Nat.dvd_prime_pow hp).mp dvd
  exact ⟨n, by rw [hm, e, two_mul, pow_add]⟩

end CatLib.ProjectiveRep.InvariantWeight
