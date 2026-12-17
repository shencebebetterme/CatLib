/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:21 +08:00
-/
module

public import CatLib.GroupTheory.MinimalConjugation
public import CatLib.GroupTheory.SolvableIndex
public import CatLib.GroupTheory.SolvableRadical

/-! # Centralization of a minimal normal p-subgroup by the radical

The action on cosets has degree a power of p. A nontrivial solvable
normal subgroup of the faithful permutation group would have a nontrivial
normal p-subgroup. On a minimal normal p-subgroup the faithful
conjugation group has no such subgroup. Thus, when the two actions have
the same kernel, the solvable radical of the original group lies in it.
-/

public section
namespace CatLib

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [prime : Fact p.Prime]

/-- In a faithful transitive action of p-power degree, a nontrivial
solvable normal subgroup forces a nontrivial normal p-subgroup. -/
theorem normal_pgroup_of_faithful_prime_power_index (J : Subgroup G)
    {n : ℕ} (index : J.index ∣ p^n) (core : J.normalCore = ⊥)
    (R : Subgroup G) [R.Normal] [Group.IsSolvable R] (ne : R ≠ ⊥) :
    ∃ P : Subgroup G, P.Normal ∧ P ≠ ⊥ ∧ P ≤ R ∧ IsPGroup p P := by
  let T := {M : Subgroup G | M.Normal ∧ M ≠ ⊥ ∧ M ≤ R}
  obtain ⟨M, ⟨_, nz, le⟩, min⟩ := T.toFinite.exists_minimal ⟨R, inferInstance, ne, le_rfl⟩
  let : Group.IsSolvable M :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective le)
  have lt : ⁅M,M⁆ < M := by
    let := M.nontrivial_iff_ne_bot.mpr nz
    have h := Group.IsSolvable.commutator_lt_top_of_nontrivial M
    rw [← map_subtype_lt_map_subtype (G' := M), map_subtype_commutator,
      ← MonoidHom.range_eq_map, range_subtype] at h
    exact h
  have ab : IsMulCommutative M := by
    apply commutator_self_eq_bot_iff.mp
    by_contra h
    have mem : ⁅M,M⁆ ∈ T := ⟨inferInstance, h, lt.le.trans le⟩
    exact lt.not_ge (min mem lt.le)
  have dvd : p ∣ Nat.card M := by
    by_contra np
    have one : J.relIndex M = 1 := Nat.eq_one_of_dvd_coprimes
      ((prime.out.coprime_iff_not_dvd.mpr np).pow_left n)
      ((relIndex_dvd_index_of_normal_right J M).trans index) (J.relIndex_dvd_card M)
    have c := normal_le_normalCore.mpr (relIndex_eq_one.mp one)
    exact nz (le_bot_iff.mp (c.trans core.le))
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := M)
  let : P.1.Characteristic := P.characteristic_of_normal inferInstance
  refine ⟨P.1.map M.subtype, inferInstance, ?_, (map_subtype_le _).trans le, P.2.map M.subtype⟩
  rw [Ne, map_eq_bot_iff_of_injective _ M.subtype_injective]
  exact P.ne_bot_of_dvd_card dvd

/-- Given a minimal normal p-subgroup and a subgroup of p-power index
with core equal to its centralizer, the radical centralizes that minimal
normal subgroup. No solvability assumption on the stabilizer is needed. -/
theorem solvableRadical_le_centralizer (A : Subgroup G) [A.Normal] (ne : A ≠ ⊥)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)
    (pa : IsPGroup p A) (J : Subgroup G) {n : ℕ} (index : J.index = p^n)
    (le : centralizer (A : Set G) ≤ J) (core : J.normalCore ≤ centralizer (A : Set G)) :
    solvableRadical G ≤ centralizer (A : Set G) := by
  let C := centralizer (A : Set G)
  let π := QuotientGroup.mk' C
  have sur := QuotientGroup.mk'_surjective C
  have trivial : (J.map π).normalCore = ⊥ := by
    have h : (J.map π).normalCore.comap π ≤ J := by
      apply (comap_mono (normalCore_le (H := J.map π))).trans
      rw [comap_map_eq, QuotientGroup.ker_mk']
      exact sup_le le_rfl le
    apply bot_unique
    apply (comap_le_comap_of_surjective sur).mp
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    exact (normal_le_normalCore.mpr h).trans core
  let R := solvableRadical G
  let : (R.map π).Normal := Normal.map inferInstance π sur
  let : Group.IsSolvable (R.map π) := Group.isSolvable_of_surjective (π.subgroupMap_surjective R)
  have eq : R.map π = ⊥ := by
    by_contra non
    obtain ⟨P, _, nz, _, grp⟩ := normal_pgroup_of_faithful_prime_power_index (J.map π)
      ((J.index_map_dvd sur).trans (dvd_of_eq index)) trivial (R.map π) non
    exact nz (eq_bot_normal_pgroup_centralizer_quotient A ne minimal pa P grp)
  rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at eq
  exact eq

end CatLib
