/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:38:41 +08:00
-/
module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Commutator.Basic

/-! # Detecting nontrivial coset actions by commutators

For the Howlett–Isaacs argument in projective special linear groups,
two opposite commutator identities suffice to exhibit a perfect normal
subgroup. No simplicity hypothesis on the ambient group is needed.
-/

public section

namespace CatLib.PSLPrime

open Subgroup
open scoped commutatorElement

variable {S : Type*} [Group S]

/-- The normal closure of a is perfect. The second commutator identity
puts b in this closure, and the first puts a in its derived subgroup. -/
theorem perfect_normalClosure {a b g h : S}
    (ra : ⁅⁅a, g⁆, b⁆ = a) (rb : ⁅⁅b, h⁆, a⁆ = b) :
    normalClosure {a} ≤ ⁅normalClosure {a}, normalClosure {a}⁆ := by
  let N := normalClosure {a}
  have ha : a ∈ N := subset_normalClosure (Set.mem_singleton _)
  have hb : b ∈ N := by
    rw [← rb]
    exact commutator_le_right ⊤ N (commutator_mem_commutator (mem_top _) ha)
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  change a ∈ ⁅N, N⁆
  rw [← ra]
  exact commutator_mem_commutator
    (commutator_le_left N ⊤ (commutator_mem_commutator ha (mem_top g))) hb

/-- A nontrivial element satisfying these identities cannot act trivially
on the cosets of any solvable subgroup. -/
theorem moves_coset (J : Subgroup S) (sol : Group.IsSolvable J)
    {a b g h : S} (na : a ≠ 1) (ra : ⁅⁅a, g⁆, b⁆ = a) (rb : ⁅⁅b, h⁆, a⁆ = b) :
    ∃ x : S ⧸ J, a • x ≠ x := by
  by_contra! fix
  have h : a ∈ J.normalCore := by
    rw [J.normalCore_eq_ker, MonoidHom.mem_ker]
    exact Equiv.Perm.ext fix
  let N := normalClosure {a}
  have le : N ≤ J :=
    (normalClosure_le_normal (Set.singleton_subset_iff.mpr h)).trans J.normalCore_le
  have : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective le)
  have ha : a ∈ N := subset_normalClosure (Set.mem_singleton _)
  have : Nontrivial N := ⟨⟨⟨a, ha⟩, 1, fun e => na (congrArg Subtype.val e)⟩⟩
  have lt := Group.IsSolvable.commutator_lt_top_of_nontrivial N
  rw [← map_subtype_lt_map_subtype (G' := N), map_subtype_commutator,
    ← MonoidHom.range_eq_map, range_subtype] at lt
  exact lt.not_ge (perfect_normalClosure ra rb)

end CatLib.PSLPrime
