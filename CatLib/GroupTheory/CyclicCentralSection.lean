/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:00:25 +08:00
-/
module

public import CatLib.GroupTheory.CyclicCentralSubgroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index

/-! # A central p-section for two elements commuting modulo the base

Lift the cyclic 2-part test from H/A to subgroups of a common ambient
group. The base A may in particular be the kernel of the action of P
on a different section.
-/

public section
namespace CatLib

open Subgroup
open scoped commutatorElement

/-- Two elements commuting modulo A normalize a common nontrivial
central section of P/A on which an odd power of one acts by a power
of the other. No assumption on the orders of the two elements is needed. -/
theorem exists_cyclic_central_section {E : Type*} [Group E] [Finite E]
    {A P H : Subgroup E} {p r : ℕ} [Fact p.Prime]
    (ap : A < P) (ph : P ≤ H) (na : H ≤ normalizer (A : Set E))
    (np : H ≤ normalizer (P : Set E)) (pp : A.relIndex P = p ^ r)
    {x y : E} (hx : x ∈ H) (hy : y ∈ H) (comm : ⁅x, y⁆ ∈ A) :
    ∃ Z : Subgroup E, A < Z ∧ Z ≤ P ∧ ⁅P, Z⁆ ≤ A ∧
      x ∈ normalizer (Z : Set E) ∧ y ∈ normalizer (Z : Set E) ∧
      ∃ m n : ℕ, Odd m ∧ ((∀ t ∈ Z, ⁅x ^ m * y ^ n, t⁆ ∈ A) ∨
        (∀ t ∈ Z, ⁅y ^ m * x ^ n, t⁆ ∈ A)) := by
  have := normal_subgroupOf_of_le_normalizer na
  let π := QuotientGroup.mk' (A.subgroupOf H)
  let R := (P.subgroupOf H).map π
  have : R.Normal := (normal_subgroupOf_of_le_normalizer np).map π
    (QuotientGroup.mk'_surjective _)
  have card : Nat.card R = A.relIndex P := by
    rw [← relIndex_ker, QuotientGroup.ker_mk', relIndex_subgroupOf ph]
  have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [card]
    have pos : 0 < A.relIndex P := Nat.card_pos (α := P ⧸ A.subgroupOf P)
    exact lt_of_le_of_ne pos (fun e => ap.not_ge (relIndex_eq_one.mp e.symm)))
  have rp : IsPGroup p R := IsPGroup.iff_card.mpr ⟨r, card.trans pp⟩
  have ker (a : H) : π a = 1 ↔ a.val ∈ A := QuotientGroup.eq_one_iff a
  have criterion (a b : H) : Commute (π a) (π b) ↔ ⁅a.val, b.val⁆ ∈ A := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ker]
    rfl
  let X : H := ⟨x, hx⟩
  let Y : H := ⟨y, hy⟩
  obtain ⟨M, ne, mr, cen, nx, ny, m, n, odd, test⟩ :=
    exists_cyclic_central_subgroup R rp ((criterion X Y).mpr comm)
  let Z := (M.comap π).map H.subtype
  have az : A ≤ Z := fun a ha =>
    ⟨⟨a, ph (ap.le ha)⟩, show π ⟨a, ph (ap.le ha)⟩ ∈ M from
      by rw [(ker ⟨a, ph (ap.le ha)⟩).mpr ha]; exact M.one_mem, rfl⟩
  have zp : Z ≤ P := by
    have sub : M.comap π ≤ P.subgroupOf H := by
      have le := comap_mono (f := π) mr
      have sub : A.subgroupOf H ≤ P.subgroupOf H := fun _ h => ap.le h
      rw [comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left sub] at le
      exact le
    rintro _ ⟨u, hu, rfl⟩
    exact sub hu
  have strict : A < Z := by
    refine lt_of_le_not_ge az fun za => ne (M.eq_bot_iff_forall.mpr ?_)
    intro v hv
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (A.subgroupOf H) v
    exact (ker u).mpr (za ⟨u, hv, rfl⟩)
  have central (u : H) (h : π u ∈ centralizer (M : Set (H ⧸ A.subgroupOf H))) :
      ∀ t ∈ Z, ⁅u.val, t⁆ ∈ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact (criterion u t).mp (mem_centralizer_iff.mp h _ ht).symm
  have norm (u : H) (h : π u ∈ normalizer (M : Set (H ⧸ A.subgroupOf H))) :
      u.val ∈ normalizer (Z : Set E) :=
    le_normalizer_map H.subtype ⟨u, le_normalizer_comap π h, rfl⟩
  refine ⟨Z, strict, zp, commutator_le.mpr ?_, norm X nx, norm Y ny, m, n, odd, ?_⟩
  · intro s hs
    exact central ⟨s, ph hs⟩ (le_centralizer_iff.mp cen ⟨⟨s, ph hs⟩, hs, rfl⟩)
  · rcases test with h | h
    · exact Or.inl (central (X ^ m * Y ^ n) (by rwa [map_mul, map_pow, map_pow]))
    · exact Or.inr (central (Y ^ m * X ^ n) (by rwa [map_mul, map_pow, map_pow]))

end CatLib
