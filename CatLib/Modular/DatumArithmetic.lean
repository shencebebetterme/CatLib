/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:08:29 +08:00
-/
module

public import CatLib.Modular.Verlinde
public import Mathlib.LinearAlgebra.UnitaryGroup
public import CatLib.FusionRing.Analysis.Spectrum

/-! # Arithmetic of an abstract modular datum (EGNO 8.17.4)

The inverse table gives the square and the codegrees. To handle all
conjugates at once we evaluate the integral entries in ℂ. This does not
require an embedding of the ambient field into ℂ or a categorification.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open Matrix
open scoped ComplexConjugate

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] (D : ModularDatum K I)
local notation "d" => D.S D.vacuum
local notation "g" => ∑ i, d i ^ 2

/-- The global dimension of a modular datum is nonzero. -/
theorem globalDimension_ne_zero : g ≠ 0 :=
  left_ne_zero_of_mul_eq_one D.globalDimension_mul_inverseVacuum

/-- The rows pair with the dual rows without using complex conjugation. -/
theorem row_orthogonality (i j : I) :
    ∑ a, D.S i a * D.S (D.based.dual j) a = if i = j then g else 0 := by
  have h := congrArg (fun M : Matrix I I K => M i j)
    (D.S.mul_nonsing_inv (D.S.isUnit_iff_isUnit_det.mp D.invertible_S))
  simp only [Matrix.mul_apply, D.inverseEntry_eq_dual, ← mul_div_assoc,
    ← Finset.sum_div, Matrix.one_apply] at h
  rw [(div_eq_iff D.globalDimension_ne_zero).mp h]
  simp [ite_mul]

/-- The square of the unnormalized table is the global dimension times duality. -/
theorem sMatrix_square (i j : I) :
    (D.S * D.S) i j = if i = D.based.dual j then g else 0 := by
  rw [Matrix.mul_apply, ← D.row_orthogonality, D.based.dual_involutive]
  exact Finset.sum_congr rfl fun a _ => by rw [D.symmetric.apply j a]

/-- A formal codegree is a sum of products of integral character values. -/
theorem codegree_isIntegral (i : I) : IsIntegral ℤ (g / d i ^ 2) := by
  have e : g = ∑ a, D.S a i * D.S a (D.based.dual i) := by
    have h := D.row_orthogonality i i
    rw [ite_eq_left rfl] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => by
      rw [D.symmetric.apply i a, D.symmetric.apply (D.based.dual i) a]
  rw [e, Finset.sum_div]
  apply IsIntegral.sum
  intro a _
  simpa only [div_mul_div_comm, D.dim_dual, sq] using
    (D.normalizedEntry_isIntegral a i).mul (D.normalizedEntry_isIntegral a (D.based.dual i))

/-- Evaluation of an integral linear combination of rows at a column is integral. -/
def integralColumn (r : I) : D.rowRing →ₐ[ℤ] integralClosure ℤ K :=
  (D.columnCharacter r).codRestrict _ fun x => by
    let : Module.Finite ℤ D.rowRing := Module.Finite.of_basis D.based.basis
    exact IsIntegral.map (D.columnCharacter r) (Algebra.IsIntegral.isIntegral x)

/-- The unnormalized entries also lie in the ring of algebraic integers. -/
def integralEntry (i j : I) : integralClosure ℤ K :=
  D.integralColumn j (D.based.basis i) * D.integralColumn D.vacuum (D.based.basis j)

@[simp] theorem integralEntry_val (i j : I) : (D.integralEntry i j : K) = D.S i j := by
  change D.columnCharacter j (D.based.basis i) *
    D.columnCharacter D.vacuum (D.based.basis j) = _
  rw [columnCharacter_basis, columnCharacter_basis, D.dim_vacuum, div_one,
    D.symmetric.apply D.vacuum j, div_mul_cancel₀ _ (D.dim_ne_zero j)]

/-- The global dimension as an algebraic integer. -/
def integralGlobalDimension : integralClosure ℤ K :=
  ∑ i, D.integralEntry D.vacuum i ^ 2

variable (σ : integralClosure ℤ K →+* ℂ)

private theorem column_dual (i j : I) :
    σ (D.integralColumn j (D.based.basis (D.based.dual i))) =
      conj (σ (D.integralColumn j (D.based.basis i))) :=
  D.based.character_star ⟨D.vacuum, D.vacuum_basis⟩
    (σ.comp (D.integralColumn j).toRingHom) i

/-- Each conjugate of a simple dimension is real. -/
theorem dimension_totallyReal (i : I) :
    conj (σ (D.integralEntry D.vacuum i)) = σ (D.integralEntry D.vacuum i) := by
  have e (j : I) : D.integralColumn D.vacuum (D.based.basis j) = D.integralEntry D.vacuum j := by
    apply Subtype.ext
    rw [integralEntry_val]
    change D.columnCharacter D.vacuum (D.based.basis j) = _
    rw [columnCharacter_basis, D.dim_vacuum, div_one, D.symmetric.apply j D.vacuum]
  rw [← e i, ← D.column_dual, e, e]
  exact congrArg σ (Subtype.ext (by simp only [integralEntry_val, D.dim_dual]))

/-- Complex conjugation on the table acts by duality in every embedding. -/
theorem entry_dual_conj (i j : I) :
    σ (D.integralEntry (D.based.dual i) j) = conj (σ (D.integralEntry i j)) := by
  have e (a : I) : D.integralEntry a j =
      D.integralColumn j (D.based.basis a) * D.integralEntry D.vacuum j := by
    simp only [integralEntry, D.vacuum_basis, map_one, one_mul]
  rw [e, e i, map_mul, map_mul, map_mul, D.column_dual, D.dimension_totallyReal]

/-- In every embedding the global dimension is a real number at least one. -/
theorem globalDimension_totallyNonnegative :
    ∃ x : ℝ, 1 ≤ x ∧ σ D.integralGlobalDimension = (x : ℂ) := by
  let f (i : I) := Complex.normSq (σ (D.integralEntry D.vacuum i))
  refine ⟨∑ i, f i, ?_, ?_⟩
  · have e : D.integralEntry D.vacuum D.vacuum = 1 := Subtype.ext (by
      rw [integralEntry_val, D.dim_vacuum]; rfl)
    have h := Finset.single_le_sum (f := f) (fun i _ => Complex.normSq_nonneg _)
      (Finset.mem_univ D.vacuum)
    simpa only [f, e, map_one, Complex.normSq_one] using h
  · simp only [integralGlobalDimension, map_sum, map_mul, Complex.ofReal_sum, f,
      ← Complex.mul_conj, D.dimension_totallyReal, sq]

private theorem integral_orthogonality (i j : I) :
    ∑ a, D.integralEntry i a * D.integralEntry (D.based.dual j) a =
      if i = j then D.integralGlobalDimension else 0 := by
  apply Subtype.ext
  split <;> simp [integralGlobalDimension, D.row_orthogonality, *]

/-- Under every complex embedding and for either square root of the
conjugate global dimension, the normalized matrix is unitary. -/
theorem normalized_totallyUnitary {z : ℂ} (hz : z ^ 2 = σ D.integralGlobalDimension) :
    Matrix.of (fun i j => σ (D.integralEntry i j) / z) ∈ Matrix.unitaryGroup I ℂ := by
  obtain ⟨x, hx, he⟩ := D.globalDimension_totallyNonnegative σ
  have pos : 0 < x := zero_lt_one.trans_le hx
  have nz : σ D.integralGlobalDimension ≠ 0 := he.trans_ne (Complex.ofReal_ne_zero.mpr pos.ne')
  have root : z ^ 2 = (↑(Real.sqrt x) : ℂ) ^ 2 := by
    rw [hz, he, ← Complex.ofReal_pow, Real.sq_sqrt pos.le]
  have real : conj z = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp root with h | h <;> simp [h]
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply]
  simp only [of_apply, conjTranspose_apply, Complex.star_def, map_div₀, real,
    ← D.entry_dual_conj, div_mul_div_comm, ← sq, hz, ← Finset.sum_div]
  have h := congrArg σ (D.integral_orthogonality i j)
  rw [map_sum] at h
  simp only [map_mul, apply_ite σ, map_zero] at h
  rw [h]
  split <;> simp [nz]

end CatLib.ModularDatum
