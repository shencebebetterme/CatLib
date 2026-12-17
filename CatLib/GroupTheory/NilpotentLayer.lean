/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:11:03 +08:00
-/
module

public import CatLib.GroupTheory.ElementaryNormal

/-! # Nonnilpotent extensions by a single elementary abelian layer

Inside a nonnilpotent solvable normal subgroup S, take a maximal nilpotent
normal subgroup F, with normality always taken in the ambient group G.
Lift a minimal nontrivial normal subgroup of G/F inside S/F to obtain M.
Maximality forces M to be nonnilpotent, while M/F is elementary abelian.
-/

public section
namespace CatLib
open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- A nonnilpotent solvable normal subgroup contains a nonnilpotent normal
subgroup just one elementary abelian layer above a nilpotent one. -/
theorem exists_nonnilpotent_elementary_layer (S : Subgroup G) [hS : S.Normal]
    [Group.IsSolvable S] (nn : ¬ Group.IsNilpotent S) :
    ∃ (M F : Subgroup G) (p : ℕ), M.Normal ∧ F.Normal ∧ M ≤ S ∧ F < M ∧
      Group.IsNilpotent F ∧ ¬ Group.IsNilpotent M ∧ p.Prime ∧ ⁅M, M⁆ ≤ F ∧
      ∀ x ∈ M, x ^ p ∈ F := by
  obtain ⟨F, ⟨hF, hFS, hnil⟩, hmax⟩ :=
    (Set.toFinite {F : Subgroup G | F.Normal ∧ F ≤ S ∧ Group.IsNilpotent F}).exists_maximal
      ⟨⊥, inferInstance, bot_le, inferInstance⟩
  let π := QuotientGroup.mk' F
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective F
  have hker : π.ker = F := QuotientGroup.ker_mk' F
  have hne : S.map π ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, hker]
    intro le
    exact nn ((le_antisymm hFS le) ▸ hnil)
  have hn : (S.map π).Normal := hS.map π hπ
  have hs : Group.IsSolvable (S.map π) :=
    Group.isSolvable_of_surjective (π.subgroupMap_surjective S)
  obtain ⟨N, p, hN, nz, le, _, hp, ab, pow⟩ := exists_minimal_normal_elementary (S.map π) hne
  let M := N.comap π
  have hFM : F < M := by
    refine lt_of_le_of_ne (hker.ge.trans (N.ker_le_comap π)) ?_
    intro eq
    apply nz
    apply comap_injective hπ
    rw [MonoidHom.comap_bot, hker]
    exact eq.symm
  have hMS : M ≤ S := by
    have h := comap_mono (f := π) le
    rwa [comap_map_eq, hker, sup_eq_left.mpr hFS] at h
  refine ⟨M, F, p, inferInstance, hF, hMS, hFM, hnil, ?_, hp, ?_, ?_⟩
  · intro hnilM
    exact hFM.not_ge (hmax ⟨inferInstance, hMS, hnilM⟩ hFM.le)
  · rw [← hker, ← Subgroup.map_eq_bot_iff, map_commutator, commutator_self_eq_bot_iff]
    dsimp [M]
    rwa [map_comap_eq_self_of_surjective hπ]
  · intro x hx
    rw [← hker, MonoidHom.mem_ker, map_pow]
    exact congrArg Subtype.val (pow ⟨π x, hx⟩)

/-- The order formulation of the nilpotent layer reduction. -/
theorem exists_nonnilpotent_layer (S : Subgroup G) [S.Normal] [Group.IsSolvable S]
    (nn : ¬ Group.IsNilpotent S) :
    ∃ (M F : Subgroup G) (p n : ℕ), M.Normal ∧ F.Normal ∧ M ≤ S ∧ F ≤ M ∧
      Group.IsNilpotent F ∧ ¬ Group.IsNilpotent M ∧ p.Prime ∧
      Nat.card M = p ^ n * Nat.card F := by
  obtain ⟨M, F, p, hM, hF, hMS, hFM, nil, nonnil, hp, _, pow⟩ :=
    exists_nonnilpotent_elementary_layer S nn
  have : Fact p.Prime := ⟨hp⟩
  have pgroup : IsPGroup p (M ⧸ F.subgroupOf M) := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (F.subgroupOf M) y
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (pow x x.property)
  obtain ⟨n, hn⟩ := pgroup.exists_card_eq
  refine ⟨M, F, p, n, hM, hF, hMS, hFM.le, nil, nonnil, hp, ?_⟩
  rw [card_eq_card_quotient_mul_card_subgroup (F.subgroupOf M), hn,
    Nat.card_congr (subgroupOfEquivOfLe hFM.le).toEquiv]

end CatLib
