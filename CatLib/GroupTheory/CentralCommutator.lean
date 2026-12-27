/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/ModularGroup/CentralCover/OddBaseTwo.lean
and GroupTheory/LowerCentralGeneration.lean.
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center

/-! # Multiplicativity and central factors of commutators -/

@[expose] public section
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- A central commutator allows the second entry to be split. -/
theorem commutatorElement_mul_right_of_mem_center (x y w : G)
    (h : ⁅x, w⁆ ∈ Subgroup.center G) : ⁅x, y * w⁆ = ⁅x, y⁆ * ⁅x, w⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, y⁆, Subgroup.mem_center_iff.mp h y,
    ← mul_assoc, mul_inv_cancel_right]

/-- A central commutator allows the first entry to be split. -/
theorem commutatorElement_mul_left_of_mem_center (x y w : G)
    (h : ⁅y, w⁆ ∈ Subgroup.center G) : ⁅x * y, w⁆ = ⁅x, w⁆ * ⁅y, w⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, Subgroup.mem_center_iff.mp h x,
    mul_inv_cancel_right, Subgroup.mem_center_iff.mp h ⁅x, w⁆]

/-- A central right factor in the first entry may be omitted. -/
theorem commutatorElement_mul_left_central {z : G} (hz : z ∈ Subgroup.center G) (x y : G) :
    ⁅x * z, y⁆ = ⁅x, y⁆ := by
  have h := commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz y).symm
  rw [commutatorElement_mul_left_of_mem_center x z y (by rw [h]; exact Subgroup.one_mem _),
    h, mul_one]

/-- A central right factor in the second entry may be omitted. -/
theorem commutatorElement_mul_right_central {z : G} (hz : z ∈ Subgroup.center G) (x y : G) :
    ⁅x, y * z⁆ = ⁅x, y⁆ := by
  have h := commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz x)
  rw [commutatorElement_mul_right_of_mem_center x y z (by rw [h]; exact Subgroup.one_mem _),
    h, mul_one]

/-- A central left factor in the first entry may be omitted. -/
theorem commutatorElement_mul_left_eq_of_mem_center {z : G} (hz : z ∈ Subgroup.center G) (x y : G) :
    ⁅z * x, y⁆ = ⁅x, y⁆ := by
  rw [← Subgroup.mem_center_iff.mp hz x, commutatorElement_mul_left_central hz]
