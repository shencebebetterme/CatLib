/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Unitarity.CStar.Decomposition
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
open CatLib
/-! # C*-categories: diagonal form and square roots of self-adjoint endomorphisms -/

universe v u

open CategoryTheory
open scoped ComplexOrder

namespace CatLib.TensorCategory

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [AdmitsLocallyFinite ℂ D]
  [HasSimpleBiproducts D] [DaggerCategory D] [DaggerLinear D] [PositiveDagger D]

namespace IsometricDecomposition

variable {Y : D} (d : IsometricDecomposition Y)

omit [AdmitsLocallyFinite ℂ D] [HasSimpleBiproducts D] [PositiveDagger D] in
/-- The endomorphisms that are diagonal in an isometric decomposition compose entrywise. -/
theorem sum_smul_comp_sum_smul (c c' : d.J → ℂ) :
    (∑ a, c a • (dagger (d.v a) ≫ d.v a)) ≫ (∑ a, c' a • (dagger (d.v a) ≫ d.v a)) =
      ∑ a, (c a * c' a) • (dagger (d.v a) ≫ d.v a) := by
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single a]
  · rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% (d.comp_dagger_self a),
      smul_smul]
  · intro b _ hb
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc,
      reassoc_of% (d.comp_dagger_of_ne a b (Ne.symm hb)), Limits.zero_comp, Limits.comp_zero,
      smul_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

omit [AdmitsLocallyFinite ℂ D] [HasSimpleBiproducts D] [PositiveDagger D] in
/-- The dagger of an endomorphism that is diagonal in an isometric decomposition. -/
theorem dagger_sum_smul (c : d.J → ℂ) :
    dagger (∑ a, c a • (dagger (d.v a) ≫ d.v a)) =
      ∑ a, starRingEnd ℂ (c a) • (dagger (d.v a) ≫ d.v a) := by
  rw [dagger_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [DaggerLinear.smul, Complex.star_def, dagger_comp, dagger_dagger]

omit [AdmitsLocallyFinite ℂ D] [HasSimpleBiproducts D] [PositiveDagger D] in
/-- An endomorphism whose eigenvectors are the summands of an isometric decomposition is
diagonal in it. -/
theorem eq_sum_smul_of_eigen {k : Y ⟶ Y} {c : d.J → ℂ} (h : ∀ a, d.v a ≫ k = c a • d.v a) :
    k = ∑ a, c a • (dagger (d.v a) ≫ d.v a) := by
  calc k = (∑ a, dagger (d.v a) ≫ d.v a) ≫ k := by rw [d.sum_dagger_comp, Category.id_comp]
    _ = ∑ a, c a • (dagger (d.v a) ≫ d.v a) := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun a _ => by rw [Category.assoc, h a, Linear.comp_smul]

end IsometricDecomposition

end CatLib.TensorCategory
