/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:54:06 +08:00
-/
module

public import CatLib.LieTheory.KillingSign
public import CatLib.LieTheory.TraceCriterion

/-! # Invariant Euclidean forms and the radical of the Killing form -/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra Module

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  (B : LinearMap.BilinForm ℝ L) (hs : LinearMap.IsSymm B) (hI : B.lieInvariant L)
  (hp : ∀ x : L, x ≠ 0 → 0 < B x x)

include B hs hI hp

/-- For an invariant positive definite form, the vectors at which the Killing
quadratic form vanishes are precisely the central vectors. -/
theorem killingForm_self_eq_zero_iff_central (x : L) :
    killingForm ℝ L x x = 0 ↔ x ∈ center ℝ L := by
  classical
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  obtain ⟨b, orth⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  have coeff (y : L) (i : Fin (finrank ℝ L)) :
      B y (b i) = b.repr y i * B (b i) (b i) := by
    calc
      B y (b i) = ∑ j, b.repr y j * B (b j) (b i) := by
        simpa only [map_sum, map_smul, LinearMap.flip_apply, smul_eq_mul] using
          (congrArg ((LinearMap.flip B) (b i)) (b.sum_repr y)).symm
      _ = _ := Finset.sum_eq_single i
        (fun j _ hji => by rw [show B (b j) (b i) = 0 from orth hji, mul_zero]) (by simp)
  have energy (i) : b.repr ⁅x, ⁅x, b i⁆⁆ i * B (b i) (b i) = - B ⁅x, b i⁆ ⁅x, b i⁆ :=
    (coeff _ i).symm.trans (hI x ⁅x, b i⁆ (b i))
  have nonpos (i) : b.repr ⁅x, ⁅x, b i⁆⁆ i ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (hp _ (b.ne_zero i))
    rw [energy]
    by_cases h : ⁅x, b i⁆ = 0
    · simp [h]
    · exact neg_nonpos.mpr (hp _ h).le
  constructor
  · intro hx
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ b] at hx
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply] at hx
    change ∑ i, b.repr ⁅x, ⁅x, b i⁆⁆ i = 0 at hx
    have all := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => nonpos i).mp hx
    have a : ad ℝ L x = 0 := by
      apply b.ext
      intro i
      change ⁅x, b i⁆ = 0
      by_contra h
      have := energy i
      rw [all i (Finset.mem_univ i), zero_mul] at this
      exact (hp _ h).ne' (neg_eq_zero.mp this.symm)
    intro y
    rw [← lie_skew]
    change -(ad ℝ L x y) = 0
    rw [a]; simp
  · intro hx
    have a : ad ℝ L x = 0 := by
      ext y
      change ⁅x, y⁆ = 0
      rw [← lie_skew, show ⁅y, x⁆ = 0 from hx y, neg_zero]
    simp [killingForm_apply_apply, a]

/-- A finite-dimensional real Lie algebra with invariant Euclidean form has
central radical. The Killing form descends to a negative definite form modulo
the center by the preceding norm criterion. -/
theorem reductive_of_invariant_posDef : HasCentralRadical ℝ L := by
  apply hasCentralRadical_of_radical_le
  intro z hz x
  let v := ⁅x, z⁆
  have hv : v ∈ center ℝ L :=
    (killingForm_self_eq_zero_iff_central B hs hI hp v).mp
      (traceForm_radical_bracket ℝ L L x ⟨z, hz⟩ v)
  by_contra h
  have horth := hI x z v
  rw [show ⁅x, v⁆ = 0 from hv x, map_zero, neg_zero] at horth
  exact (hp _ h).ne' horth

end CatLib.LieTheory
