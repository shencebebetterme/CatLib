/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:45:35 +08:00
-/
module

public import CatLib.GroupTheory.SimpleSection
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.Data.Nat.Prime.Basic

/-! # Solvable subgroups of prime power index

Condition Cₚ of Howlett and Isaacs, *On groups of central type*, §2,
is inherited as an obstruction from any quotient of a subnormal subgroup.
In particular the obstruction applies to every composition factor. The
proof keeps the divisibility of indices before specializing to a prime
power, as in the proof of their Theorem 7.3, Step 2.
-/

@[expose] public section
namespace CatLib

open Subgroup

/-- Condition Cₚ excludes solvable subgroups of p-power index. -/
def SatisfiesCp (S : Type*) [Group S] (p : ℕ) : Prop :=
  ∀ J : Subgroup S, Group.IsSolvable J → ∀ n : ℕ, J.index ≠ p ^ n

variable {G S : Type*} [Group G] [Finite G] [Group S]

/-- For a subnormal subgroup, the intersection index divides the
original index. Restriction to a general subgroup need not satisfy this. -/
theorem relIndex_dvd_index_of_subnormal (I : Subgroup G) {H : Subgroup G}
    (hn : H.IsSubnormal) : I.relIndex H ∣ I.index := by
  induction hn with
  | top => rw [relIndex_top_right]
  | step H K le _ _ ih =>
    rw [← relIndex_subgroupOf le]
    exact (relIndex_dvd_index_of_normal_right (I.subgroupOf K) (H.subgroupOf K)).trans ih

/-- Solvable subgroup indices descend by divisibility to all quotients
of subnormal subgroups, hence in particular to all composition factors. -/
theorem solvable_index_of_subnormal_quotient (I : Subgroup G) [Group.IsSolvable I]
    {H : Subgroup G} (hn : H.IsSubnormal) (f : H →* S) (sur : Function.Surjective f) :
    ∃ J : Subgroup S, Group.IsSolvable J ∧ J.index ∣ I.index := by
  let K := I.subgroupOf H
  let : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective
    (H.subtype.subgroupComap_injective I H.subtype_injective)
  exact ⟨K.map f, Group.isSolvable_of_surjective (f.subgroupMap_surjective K),
    (K.index_map_dvd sur).trans (relIndex_dvd_index_of_subnormal I hn)⟩

/-- A solvable subgroup of p-power index rules out Cₚ on every
composition factor simultaneously. -/
theorem not_satisfiesCp_of_subnormal_quotient (I : Subgroup G) [Group.IsSolvable I]
    {p n : ℕ} (prime : p.Prime) (d : I.index ∣ p^n) {H : Subgroup G}
    (hn : H.IsSubnormal) (f : H →* S) (sur : Function.Surjective f) :
    ¬ SatisfiesCp S p := by
  obtain ⟨J, sol, dvd⟩ := solvable_index_of_subnormal_quotient I hn f sur
  obtain ⟨m, _, eq⟩ := (Nat.dvd_prime_pow prime).mp (dvd.trans d)
  exact fun cp => cp J sol m eq

end CatLib
