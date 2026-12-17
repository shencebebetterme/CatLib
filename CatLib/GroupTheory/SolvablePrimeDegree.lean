/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:49:44 +08:00
-/
module

public import CatLib.GroupTheory.ElementaryNormal
public import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Transitive

/-! # Solvable permutation groups of prime degree

For a solvable group acting faithfully on p points, if p divides the
group order then the order is at most p(p−1). A nontrivial abelian
normal subgroup acts regularly, and its generators have conjugacy
classes of size at most p−1. This avoids classifying the subgroups of
the ambient permutation group.
-/

public section

namespace CatLib

open Subgroup MulAction

variable (G X : Type*) [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X]

/-- A faithful action on p points is transitive if p is prime and
divides the group order. An element of order p has a full orbit. -/
theorem pretransitive_of_prime_degree (hp : Nat.Prime (Nat.card X))
    (div : Nat.card X ∣ Nat.card G) : IsPretransitive G X := by
  have : Fact (Nat.card X).Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) _ div
  obtain ⟨x, hx⟩ : ∃ x : X, a • x ≠ x := by
    by_contra! fix
    have e : a = 1 := FaithfulSMul.eq_of_smul_eq_smul fun x : X => by rw [fix, one_smul]
    rw [e, orderOf_one] at ha
    exact hp.ne_one ha.symm
  have full : orbit (zpowers a) x = Set.univ := by
    have non : (orbit (zpowers a) x).Nontrivial :=
      ⟨a • x, ⟨⟨a, mem_zpowers a⟩, rfl⟩, x, mem_orbit_self x, hx⟩
    rw [Set.eq_univ_iff_ncard, eq_comm, ← hp.dvd_iff_eq ((Set.one_lt_ncard).mpr non).ne']
    have d := (stabilizer (zpowers a) x).index_dvd_card
    rw [Nat.card_zpowers, ha] at d
    change Nat.card (orbit (zpowers a) x) ∣ Nat.card X
    rw [Nat.card_congr (orbitEquivQuotientStabilizer _ _)]
    exact d
  rw [isPretransitive_iff_base x]
  intro y
  obtain ⟨g, e⟩ := Set.eq_univ_iff_forall.mp full y
  exact ⟨g.val, e⟩

omit [Finite G] in
/-- A permutation centralizing a transitive subgroup is determined by
its value at any one point. -/
private theorem card_centralizer_of_transitive (N : Subgroup G)
    [IsPretransitive N X] (x : X) :
    Nat.card (centralizer (N : Set G)) ≤ Nat.card X := by
  apply Nat.card_le_card_of_injective (fun g : centralizer (N : Set G) => g.val • x)
  intro g h eq
  change g.val • x = h.val • x at eq
  apply Subtype.ext
  refine FaithfulSMul.eq_of_smul_eq_smul (fun y : X => ?_)
  obtain ⟨n, rfl⟩ := exists_smul_eq N x y
  change g.val • n.val • x = h.val • n.val • x
  rw [← mul_smul, ← mul_smul, ← mem_centralizer_iff.mp g.property _ n.property,
    ← mem_centralizer_iff.mp h.property _ n.property, mul_smul, mul_smul, eq]

/-- The elementary order bound for a solvable faithful permutation
group whose prime degree divides its order. -/
theorem card_le_of_solvable_prime_degree [Group.IsSolvable G]
    (hp : Nat.Prime (Nat.card X)) (div : Nat.card X ∣ Nat.card G) :
    Nat.card G ≤ Nat.card X * (Nat.card X - 1) := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos div))
  have : Nonempty X := (Nat.card_ne_zero.mp hp.ne_zero).1
  obtain ⟨x⟩ := ‹Nonempty X›
  have := pretransitive_of_prime_degree G X hp div
  have : IsPreprimitive G X := IsPreprimitive.of_prime_card hp
  obtain ⟨N, _, normal, ne, _, _, _, ab, _⟩ :=
    exists_minimal_normal_elementary (⊤ : Subgroup G) top_ne_bot
  have trans : IsPretransitive N X := by
    apply IsQuasiPreprimitive.isPretransitive_of_normal (G := G)
    intro h
    apply ne
    refine N.eq_bot_iff_forall.mpr fun n hn => ?_
    refine FaithfulSMul.eq_of_smul_eq_smul (fun y : X => ?_)
    rw [one_smul]
    exact Set.eq_univ_iff_forall.mp h y ⟨n, hn⟩
  have small := card_centralizer_of_transitive G X N x
  have card : Nat.card N = Nat.card X := le_antisymm
    ((card_le_of_le (le_centralizer_iff_isMulCommutative.mpr ab)).trans small)
    (Nat.card_le_card_of_surjective (fun n : N => n • x) (fun y => exists_smul_eq N x y))
  have : Fact (Nat.card X).Prime := ⟨hp⟩
  obtain ⟨a, ord⟩ := exists_prime_orderOf_dvd_card' (G := N) _ (dvd_of_eq card.symm)
  have gen : zpowers a.val = N := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr a.property) ?_
    rw [Nat.card_zpowers, orderOf_submonoid a, ord, card]
  have sub : centralizer {a.val} ≤ centralizer (N : Set G) := by
    rw [le_centralizer_iff]
    apply gen.ge.trans
    rw [zpowers_le]
    exact mem_centralizer_iff.mpr fun g hg => mem_centralizer_singleton_iff.mp hg
  have idx : (centralizer {a.val}).index < Nat.card X := by
    rw [Subgroup.index_centralizer_eq_ncard, ← card]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    constructor
    · intro b hb
      obtain ⟨g, rfl⟩ := isConj_iff.mp hb
      exact normal.conj_mem _ a.property _
    · intro h
      have one : a.val = 1 := isConj_one_left.mp (h N.one_mem)
      have e : a = 1 := Subtype.ext one
      rw [e, orderOf_one] at ord
      exact hp.ne_one ord.symm
  rw [← (centralizer {a.val}).card_mul_index]
  exact Nat.mul_le_mul ((card_le_of_le sub).trans small) (by omega)

end CatLib
