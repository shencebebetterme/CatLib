/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:36:22 +08:00
-/
module

public import CatLib.LinearAlgebra.PerronCone
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Perron eigenoperators in finite-dimensional C*-algebras

The Perron eigenvector is an invertible positive element. The proof
uses the spectral order and allows noncommutative algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.PerronCone

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

/-- A positive unit dominates a positive multiple of every positive
element. -/
theorem dominates {a : A} (ha : IsStrictlyPositive a) (b : A) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r • b ≤ a := by
  obtain ⟨s,hs,le⟩ :=
    (CFC.exists_pos_algebraMap_le_iff a (.of_nonneg ha.nonneg)).mpr
      (fun _ hx => ha.spectrum_pos hx)
  have p := norm_pos_iff.mpr hb.ne'
  refine ⟨s / ‖b‖,div_pos hs p,?_⟩
  have h := smul_le_smul_of_nonneg_left
    (IsSelfAdjoint.le_algebraMap_norm_self b (.of_nonneg hb.le)) (div_pos hs p).le
  apply h.trans
  rw [Algebra.algebraMap_eq_smul_one,smul_smul,div_mul_cancel₀ _ p.ne',
    ← Algebra.algebraMap_eq_smul_one]
  exact le

/-- A positivity-improving operator on a finite-dimensional C*-algebra
has an invertible positive eigenvector, unique up to positive scale. -/
theorem eigenoperator [FiniteDimensional ℂ A] (T : A →ₗ[ℂ] A)
    (pos : ∀ x, 0 < x → IsStrictlyPositive (T x)) :
    ∃ (r : ℝ) (x : A), 0 < r ∧ IsStrictlyPositive x ∧ T x = (r : ℂ) • x ∧
      ∀ y, 0 < y → ∀ s : ℝ, T y = (s : ℂ) • y → s = r ∧ ∃ c : ℝ, 0 < c ∧ y = (c : ℂ) • x := by
  let : FiniteDimensional ℝ A := Module.Finite.trans ℂ A
  have p : StronglyPositive (T.restrictScalars ℝ) := by
    intro x hx
    have u := pos x hx
    exact ⟨lt_of_le_of_ne u.nonneg u.isUnit.ne_zero.symm,dominates u⟩
  obtain ⟨r,x,hr,hx,e,u⟩ := eigenline p (zero_lt_one : (0 : A) < 1)
  change T x = r • x at e
  have inv : x = r⁻¹ • T x := by rw [e,inv_smul_smul₀ hr.ne']
  have ix : IsUnit x := by
    rw [inv,Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).map (algebraMap ℝ A)).mul
      (pos x hx).isUnit
  refine ⟨r,x,hr,⟨hx.le,ix⟩,by rwa [Complex.coe_smul],?_⟩
  intro y hy s t
  rw [Complex.coe_smul] at t
  obtain ⟨a,c,hc,d⟩ := u y hy s t
  exact ⟨a,c,hc,by rwa [Complex.coe_smul]⟩

end CatLib.PerronCone
