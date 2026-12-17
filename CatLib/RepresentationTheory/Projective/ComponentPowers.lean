/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:51:31 +08:00
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-! # Two local power bounds for components

An element normalizing a subgroup acts by an inner automorphism after
raising it to the order of the outer automorphism group. Within the
subgroup the index of a cyclic subgroup controls the powers of elements
centralizing a generator.
-/

public section
namespace CatLib.ProjectiveRep

open Subgroup

variable {G : Type*} [Group G]

/-- Inner automorphisms form a normal subgroup of the automorphism group. -/
theorem inner_normal (G : Type*) [Group G] :
    (MulAut.conj (G := G)).range.Normal where
  conj_mem := by
    rintro _ ⟨a, rfl⟩ f
    refine ⟨f a, ?_⟩
    ext x
    simp [MulAut.conj_apply]

/-- A normalizing element, raised to the order of the outer automorphism
group, factors into an element of the subgroup and a centralizing element. -/
theorem normalizer_power (E : Subgroup G) {y : G} (hy : y ∈ normalizer (E : Set G)) :
    ∃ (a : E) (z : G), y ^ (MulAut.conj (G := E)).range.index = a * z ∧
      ∀ t : E, Commute (t : G) z := by
  let := inner_normal E
  let n := (MulAut.conj (G := E)).range.index
  let Y : normalizer (E : Set G) := ⟨y, hy⟩
  obtain ⟨a, ha⟩ := (MulAut.conj (G := E)).range.pow_index_mem (E.normalizerMonoidHom Y)
  rw [← map_pow] at ha
  refine ⟨a, (a : G)⁻¹ * y^n, (mul_inv_cancel_left _ _).symm, ?_⟩
  intro t
  have ht : (a : G) * t * (a : G)⁻¹ = y^n * t * (y^n)⁻¹ :=
    congrArg (fun f : MulAut E => (f t : G)) ha
  show (t : G) * ((a : G)⁻¹ * y^n) = (a : G)⁻¹ * y^n * t
  calc
    _ = (a : G)⁻¹ * (a * (t : G) * (a : G)⁻¹) * y^n := by group
    _ = _ := by rw [ht]; group

/-- Inside the centralizer of a cyclic subgroup the subgroup is normal,
and its relative index divides the ambient index. -/
theorem pow_index_mem_of_centralizes (P : Subgroup G) [IsCyclic P] {a : G}
    (ha : a ∈ centralizer (P : Set G)) : a ^ P.index ∈ P := by
  let C := centralizer (P : Set G)
  have le : P ≤ C := Subgroup.le_centralizer P
  let : (P.subgroupOf C).Normal := (normal_subgroupOf_iff_le_normalizer le).mpr
    (centralizer_le_normalizer _)
  have d : (P.subgroupOf C).index ∣ P.index := relIndex_dvd_index_of_le le
  obtain ⟨m, hm⟩ := d
  have mem : a ^ (P.subgroupOf C).index ∈ P :=
    (P.subgroupOf C).pow_index_mem (⟨a, ha⟩ : C)
  rw [hm, pow_mul]
  exact P.pow_mem mem m

end CatLib.ProjectiveRep
