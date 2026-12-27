/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/MarkedWord/LowerCentral.
-/
module

public import CatLib.GroupTheory.GroupAlgebra.Augmentation
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open MonoidAlgebra

open scoped commutatorElement

namespace CatLib.GroupAlgebra

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

/-- The `m`-th dimension subgroup of a group `G` over `k`: the elements `g` for which `g - 1`
lies in the `m`-th power of the augmentation ideal of the group algebra `k[G]`. -/
noncomputable def dimSubgroup (m : ℕ) : Subgroup G where
  carrier := {g | single g (1 : k) - 1 ∈ augPow k G m}
  one_mem' := by
    change single (1 : G) (1 : k) - 1 ∈ augPow k G m
    rw [← one_def, sub_self]
    exact zero_mem _
  mul_mem' := by
    intro g h hg hh
    change single (g * h) (1 : k) - 1 ∈ augPow k G m
    have e : single (g * h) (1 : k) - 1 =
        single g (1 : k) * (single h (1 : k) - 1) + (single g (1 : k) - 1) := by
      rw [mul_sub, single_mul_single, mul_one, mul_one]
      abel
    rw [e]
    exact add_mem (mul_mem_augPow_left _ hh) hg
  inv_mem' := by
    intro g hg
    change single g⁻¹ (1 : k) - 1 ∈ augPow k G m
    have e : single g⁻¹ (1 : k) - 1 = -(single g⁻¹ (1 : k) * (single g (1 : k) - 1)) := by
      rw [mul_sub, single_mul_single, inv_mul_cancel, mul_one, mul_one, one_def]
      abel
    rw [e]
    exact neg_mem (mul_mem_augPow_left _ hg)

variable {k G}

/-- Membership in a dimension subgroup. -/
theorem mem_dimSubgroup {m : ℕ} {g : G} :
    g ∈ dimSubgroup k G m ↔ single g (1 : k) - 1 ∈ augPow k G m :=
  Iff.rfl

/-- In the group algebra, `[g, h] - 1 = ((g - 1) (h - 1) - (h - 1) (g - 1)) g⁻¹ h⁻¹`. -/
theorem single_commutator_sub_one (g h : G) :
    single ⁅g, h⁆ (1 : k) - 1 =
      ((single g (1 : k) - 1) * (single h (1 : k) - 1) -
        (single h (1 : k) - 1) * (single g (1 : k) - 1)) * single (g⁻¹ * h⁻¹) (1 : k) := by
  have e : (single g (1 : k) - 1) * (single h (1 : k) - 1) -
      (single h (1 : k) - 1) * (single g (1 : k) - 1) =
      single (g * h) (1 : k) - single (h * g) (1 : k) := by
    simp only [sub_mul, mul_sub, single_mul_single, mul_one, one_mul]
    abel
  have h1 : g * h * (g⁻¹ * h⁻¹) = ⁅g, h⁆ := by
    rw [commutatorElement_def, mul_assoc, mul_assoc, mul_assoc]
  have h2 : h * g * (g⁻¹ * h⁻¹) = 1 := by group
  rw [e, sub_mul, single_mul_single, single_mul_single, mul_one, h1, h2, one_def]

/-- The `d`-th term of the lower central series of a group (numbered from `0`) lies in the
`(d + 1)`-st dimension subgroup. -/
theorem lowerCentralSeries_le_dimSubgroup (d : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries d ≤ dimSubgroup k G (d + 1) := by
  induction d with
  | zero =>
    intro g _
    rw [mem_dimSubgroup, augPow_one]
    exact single_sub_one_mem g
  | succ d ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro g hg h _
    have hh : single h (1 : k) - 1 ∈ augPow k G 1 := by
      rw [augPow_one]
      exact single_sub_one_mem h
    have hg' : single g (1 : k) - 1 ∈ augPow k G (d + 1) := ih hg
    rw [mem_dimSubgroup, single_commutator_sub_one]
    refine mul_mem_augPow_right (sub_mem ?_ ?_) _
    · exact mul_mem_augPow_add hg' hh
    · have h3 := mul_mem_augPow_add hh hg'
      rwa [Nat.add_comm 1 (d + 1)] at h3

/-- For an element `c` of the `d`-th term of the lower central series of a group (numbered from
`0`), the element `c - 1` of the group algebra lies in the `(d + 1)`-st power of the augmentation
ideal. -/
theorem single_sub_one_mem_augPow_of_mem_lowerCentralSeries {d : ℕ} {c : G}
    (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries d) :
    single c (1 : k) - 1 ∈ augPow k G (d + 1) :=
  lowerCentralSeries_le_dimSubgroup d hc

end CatLib.GroupAlgebra
