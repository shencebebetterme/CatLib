/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:48:32 +08:00
-/
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.Preorder.Finite

/-! # The solvable radical of a finite group

The join of a solvable normal subgroup and a solvable subgroup is
solvable. Hence the supremum of the solvable normal subgroups of a
finite group is itself solvable. Its quotient has trivial radical.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Subgroup

variable {G : Type*} [Group G]

/-- Solvability of a subgroup pulled back along a homomorphism with
solvable kernel. -/
theorem solvable_comap {L : Type*} [Group L] (f : G →* L) [Group.IsSolvable f.ker]
    (I : Subgroup L) [Group.IsSolvable I] : Group.IsSolvable (I.comap f) := by
  have le : f.ker ≤ I.comap f := by
    intro x hx
    rw [mem_comap, MonoidHom.mem_ker.mp hx]
    exact I.one_mem
  apply Group.isSolvable_of_ker_le_range (inclusion le) (f.subgroupComap I)
  intro x hx
  have eq : f x.val = 1 := congrArg Subtype.val (show f.subgroupComap I x = 1 from hx)
  exact ⟨⟨x.val, eq⟩, rfl⟩

/-- Extending a solvable normal subgroup by a solvable subgroup
preserves solvability. -/
theorem solvable_sup (H N : Subgroup G) [Group.IsSolvable H] [N.Normal]
    [Group.IsSolvable N] : Group.IsSolvable (H ⊔ N : Subgroup G) := by
  let π := QuotientGroup.mk' N
  let : Group.IsSolvable π.ker := by rw [QuotientGroup.ker_mk']; infer_instance
  let : Group.IsSolvable (H.map π) :=
    Group.isSolvable_of_surjective (π.subgroupMap_surjective H)
  have h := solvable_comap π (H.map π)
  rwa [comap_map_eq, QuotientGroup.ker_mk'] at h

/-- The largest solvable normal subgroup of a finite group. -/
def solvableRadical (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}

theorem le_solvableRadical (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    N ≤ solvableRadical G :=
  le_sSup (s := {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}) ⟨inferInstance, inferInstance⟩

variable [Finite G]

theorem solvableRadical_isGreatest (G : Type*) [Group G] [Finite G] :
    IsGreatest {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} (solvableRadical G) := by
  let T := {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}
  obtain ⟨R, ⟨_, _⟩, maxR⟩ := T.toFinite.exists_maximal ⟨⊥, inferInstance, inferInstance⟩
  have top : IsGreatest T R := by
    refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
    rintro N ⟨_, _⟩
    have join : R ⊔ N ∈ T := ⟨inferInstance, solvable_sup R N⟩
    exact le_sup_right.trans (maxR join le_sup_left)
  rw [solvableRadical, top.csSup_eq]
  exact top

instance solvableRadical_normal : (solvableRadical G).Normal :=
  (solvableRadical_isGreatest G).1.1

instance solvableRadical_solvable : Group.IsSolvable (solvableRadical G) :=
  (solvableRadical_isGreatest G).1.2

/-- The quotient by the radical has no nontrivial solvable normal subgroup. -/
theorem eq_bot_of_solvable_normal_quotient_radical (N : Subgroup (G ⧸ solvableRadical G))
    [N.Normal] [Group.IsSolvable N] : N = ⊥ := by
  let R := solvableRadical G
  let π := QuotientGroup.mk' R
  let : Group.IsSolvable π.ker := by rw [QuotientGroup.ker_mk']; infer_instance
  let := solvable_comap π N
  apply comap_injective (QuotientGroup.mk'_surjective R)
  rw [MonoidHom.comap_bot]
  exact le_antisymm (by rw [QuotientGroup.ker_mk']; exact le_solvableRadical _) (ker_le_comap _ _)

end CatLib
