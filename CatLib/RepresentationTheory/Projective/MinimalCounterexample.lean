/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:46:33 +08:00
-/
module

public import CatLib.GroupTheory.SolvableIndex
public import CatLib.GroupTheory.SolvableRadical
public import CatLib.RepresentationTheory.Projective.Inertia
public import Mathlib.GroupTheory.Nilpotent

/-! # Howlett–Isaacs, Theorem 7.3, Step 2

In the convention of EGNO 7.12.23 the group already denotes the central
quotient. Among hypothetical nonsolvable groups of central type, choose
one of least order. A nontrivial solvable normal subgroup gives a solvable
inertia group whose index divides the subgroup order. For every prime p
dividing a nilpotent normal subgroup, the inertia group of a normal Sylow
p-subgroup then implies failure of Cₚ on every composition factor.
-/

public section
namespace CatLib

open Subgroup

universe u v
variable {k : Type u} [Field k] {G : Type v} [Group G]

namespace IsCentralType

/-- Minimality refers to the order of the group admitting the
nondegenerate multiplier, with the field and universe held fixed. -/
structure MinimalCounterexample (k : Type u) [Field k] (G : Type v) [Group G] [Finite G] :
    Prop where
  central : IsCentralType k G
  nonsolvable : ¬ Group.IsSolvable G
  smaller : ∀ (D : Type v) [Group D] [Finite D], Nat.card D < Nat.card G →
    IsCentralType k D → Group.IsSolvable D

variable [Finite G]

/-- A failure of solvability gives one of minimal order. -/
theorem exists_minimal_counterexample (h : IsCentralType k G) (ns : ¬ Group.IsSolvable G) :
    ∃ (D : Type v) (_ : Group D) (_ : Finite D), MinimalCounterexample k D := by
  classical
  let P := fun n : ℕ => ∃ (D : Type v) (_ : Group D) (_ : Finite D),
    Nat.card D = n ∧ IsCentralType k D ∧ ¬ Group.IsSolvable D
  have ex : ∃ n, P n := ⟨_, G, inferInstance, inferInstance, rfl, h, ns⟩
  obtain ⟨D, _, _, eq, c, non⟩ := Nat.find_spec ex
  refine ⟨D, _, inferInstance, c, non, ?_⟩
  intro E _ _ lt ce
  by_contra ne
  rw [eq] at lt
  exact Nat.find_min ex lt ⟨E, _, inferInstance, rfl, ce, ne⟩

namespace MinimalCounterexample

/-- A central type subgroup in the quotient by a nontrivial normal
subgroup has strictly smaller order than the original group. -/
theorem solvable_inertia_quotient (m : MinimalCounterexample k G)
    (N : Subgroup G) [N.Normal] (ne : N ≠ ⊥)
    (J : Subgroup (G ⧸ N)) (c : IsCentralType k J) : Group.IsSolvable J := by
  have lt : Nat.card J < Nat.card G := by
    apply (Nat.card_le_card_of_injective _ J.subtype_injective).trans_lt
    rw [← N.index_eq_card, ← N.index_mul_card]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
      (Finite.one_lt_card_iff_nontrivial.mpr (N.nontrivial_iff_ne_bot.mpr ne))
  exact m.smaller J lt c

variable [IsAlgClosed k]

/-- In a minimal counterexample every nontrivial solvable normal subgroup
is contained in a solvable subgroup of index dividing its order. -/
theorem solvable_inertia (m : MinimalCounterexample k G)
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] (ne : N ≠ ⊥) :
    ∃ (I : Subgroup G) (d : ℕ), N ≤ I ∧ Group.IsSolvable I ∧
      Nat.card N = I.index * d^2 := by
  obtain ⟨J, d, c, _, eq, _⟩ := m.central.exists_inertia N
  let := m.solvable_inertia_quotient N ne J c
  let π := QuotientGroup.mk' N
  let : Group.IsSolvable π.ker := by rw [QuotientGroup.ker_mk']; infer_instance
  refine ⟨J.comap π, d, ?_, solvable_comap π J, ?_⟩
  · intro x hx
    change (x : G ⧸ N) ∈ J
    rw [(QuotientGroup.eq_one_iff _).mpr hx]
    exact J.one_mem
  · rwa [J.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]

/-- The normal p-subgroup version, with no assumption on the quotient
of the subnormal subgroup. -/
theorem not_satisfiesCp_of_normal_pgroup (m : MinimalCounterexample k G)
    {N : Subgroup G} [N.Normal] (ne : N ≠ ⊥) {p : ℕ} [prime : Fact p.Prime]
    (grp : IsPGroup p N) {S : Type*} [Group S] {H : Subgroup G}
    (hn : H.IsSubnormal) (f : H →* S) (sur : Function.Surjective f) :
    ¬ SatisfiesCp S p := by
  let := grp.isNilpotent
  obtain ⟨I, d, _, _, eq⟩ := m.solvable_inertia N ne
  obtain ⟨a, size⟩ := IsPGroup.iff_card.mp grp
  exact not_satisfiesCp_of_subnormal_quotient I prime.out
    (show I.index ∣ p^a from ⟨d^2, size.symm.trans eq⟩) hn f sur

/-- Howlett–Isaacs 7.3, Step 2. Every prime dividing a nilpotent
normal subgroup fails Cₚ on every subnormal quotient. In particular
one may take the nilpotent solvable radical from their Step 1 and any
nonabelian composition factor. -/
theorem not_satisfiesCp (m : MinimalCounterexample k G)
    (R : Subgroup G) [R.Normal] [Group.IsNilpotent R] {p : ℕ} [Fact p.Prime]
    (d : p ∣ Nat.card R) {S : Type*} [Group S] {H : Subgroup G}
    (hn : H.IsSubnormal) (f : H →* S) (sur : Function.Surjective f) :
    ¬ SatisfiesCp S p := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := R)
  let : P.1.Characteristic := P.characteristic_of_normal inferInstance
  have ne : P.1.map R.subtype ≠ ⊥ := by
    rw [Ne, map_eq_bot_iff_of_injective _ R.subtype_injective]
    exact P.ne_bot_of_dvd_card d
  exact m.not_satisfiesCp_of_normal_pgroup ne (P.2.map R.subtype) hn f sur

end MinimalCounterexample
end IsCentralType
end CatLib
