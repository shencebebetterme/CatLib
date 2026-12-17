/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:08:18 +08:00
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.Filtration
import Mathlib.Tactic.NoncommRing

/-! # Commutators in the word-length filtration -/

@[expose] public section

namespace CatLib.LieTheory

open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "F" => envelopingFiltration K L

private theorem filtration_succ (n : ℕ) : F (n + 1) = F n * F 1 := by
  simp only [envelopingFiltration, pow_succ, pow_zero, one_mul]

private theorem scalar_lie (r : K) (z : U) : ⁅algebraMap K U r, z⁆ = 0 :=
  sub_eq_zero.mpr (Algebra.commutes r z)

private theorem lie_scalar (r : K) (z : U) : ⁅z, algebraMap K U r⁆ = 0 :=
  sub_eq_zero.mpr (Algebra.commutes r z).symm

/-- The degree-zero piece consists of scalars, which commute in the enveloping
algebra itself. This also covers the degree-zero part of its associated graded algebra. -/
theorem enveloping_degree_zero_commute {a : U} (ha : a ∈ F 0) (b : U) : Commute a b := by
  rw [envelopingFiltration, pow_zero] at ha
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp ha
  exact Algebra.commutes r b

private theorem split_degree_one {z : U} (hz : z ∈ F 1) :
    ∃ (r : K) (x : L), algebraMap K U r + UniversalEnvelopingAlgebra.ι K x = z := by
  rw [envelopingFiltration, pow_one, Submodule.mem_sup] at hz
  obtain ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩ := hz
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp ha
  exact ⟨r, x, rfl⟩

private theorem lie_mem_degree_one {a b : U} (ha : a ∈ F 1) (hb : b ∈ F 1) :
    ⁅a, b⁆ ∈ F 1 := by
  obtain ⟨r, x, rfl⟩ := split_degree_one ha
  obtain ⟨s, y, rfl⟩ := split_degree_one hb
  rw [add_lie, scalar_lie, zero_add, lie_add, lie_scalar, zero_add,
    ← (UniversalEnvelopingAlgebra.ι K).map_lie]
  rw [envelopingFiltration, pow_one]
  exact Submodule.mem_sup_right ⟨_, rfl⟩

/-- Bracketing with a filtered degree-one element preserves every filtered piece. -/
theorem lie_mem_envelopingFiltration_of_degree_one {a : U} (ha : a ∈ F 1)
    {q : ℕ} {b : U} (hb : b ∈ F q) : ⁅a, b⁆ ∈ F q := by
  induction q generalizing b with
  | zero =>
    rw [Ring.lie_def, sub_eq_zero.mpr (enveloping_degree_zero_commute hb a).eq.symm]
    exact (F 0).zero_mem
  | succ q ih =>
    rw [filtration_succ] at hb
    refine Submodule.mul_induction_on (C := fun z ↦ ⁅a, z⁆ ∈ F (q + 1)) hb ?_ ?_
    · intro c hc d hd
      have deriv : ⁅a, c * d⁆ = ⁅a, c⁆ * d + c * ⁅a, d⁆ := by
        simp only [Ring.lie_def]; noncomm_ring
      rw [deriv]
      exact (F (q + 1)).add_mem (mul_mem_envelopingFiltration K L (ih hc) hd)
        (mul_mem_envelopingFiltration K L hc (lie_mem_degree_one ha hd))
    · intro c d hc hd
      rw [lie_add]
      exact (F (q + 1)).add_mem hc hd

/-- The commutator of filtered degrees at most `p` and `q` has degree at most
`p + q - 1`. Degree-zero elements are scalars and commute with the whole algebra. -/
theorem lie_mem_envelopingFiltration {p q : ℕ} {a b : U} (ha : a ∈ F p) (hb : b ∈ F q) :
    ⁅a, b⁆ ∈ F (p + q - 1) := by
  cases q with
  | zero =>
    rw [Ring.lie_def, sub_eq_zero.mpr (enveloping_degree_zero_commute hb a).eq.symm]
    exact Submodule.zero_mem _
  | succ q =>
    simp only [Nat.add_succ, Nat.succ_sub_one]
    induction p generalizing a with
    | zero =>
      rw [Ring.lie_def, sub_eq_zero.mpr (enveloping_degree_zero_commute ha b).eq]
      exact Submodule.zero_mem _
    | succ p ih =>
      rw [filtration_succ] at ha
      refine Submodule.mul_induction_on (C := fun z ↦ ⁅z, b⁆ ∈ F (p + 1 + q)) ha ?_ ?_
      · intro c hc d hd
        have deriv : ⁅c * d, b⁆ = c * ⁅d, b⁆ + ⁅c, b⁆ * d := by
          simp only [Ring.lie_def]; noncomm_ring
        rw [deriv]
        apply Submodule.add_mem
        · simpa only [Nat.succ_add, Nat.add_succ] using mul_mem_envelopingFiltration K L
            hc (lie_mem_envelopingFiltration_of_degree_one hd hb)
        · simpa only [Nat.succ_add] using mul_mem_envelopingFiltration K L (ih hc) hd
      · intro c d hc hd
        rw [add_lie]
        exact Submodule.add_mem _ hc hd

/-- The two product orders give the same class modulo terms of lower total degree. -/
theorem enveloping_product_classes_commute {p q : ℕ} {a b : U} (ha : a ∈ F p) (hb : b ∈ F q) :
    (Submodule.Quotient.mk (a * b) : U ⧸ F (p + q - 1)) = Submodule.Quotient.mk (b * a) :=
  (Submodule.Quotient.eq _).mpr (lie_mem_envelopingFiltration ha hb)

end CatLib.LieTheory
