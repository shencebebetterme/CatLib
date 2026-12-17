/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:21:36 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.MonadBarContraction
public import CatLib.TensorCategory.Module.Hochschild
public import CatLib.TensorCategory.Module.CanonicalDimensionInterpolation
public import CatLib.TensorCategory.Module.LeftActionMonad
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Positive Hochschild cohomology of a separable algebra (EGNO 9.1.1)

A bimodule section of multiplication makes the left multiplication monad
on right modules separable. Its bar contraction works with any bimodule
of coefficients and over any commutative scalar ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)
  (k : Type*) [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (M : Bimod A A)

/-- Every cocycle of positive degree in the actual Hochschild complex is a coboundary. -/
theorem exists_primitive_of_separable (hA : IsSeparableAlgebraObject A.X)
    (n : ℕ) (f : power A (n+1) ⟶ M.X) (hf : differential A k M (n+1) f = 0) :
    ∃ g, differential A k M n g = f := by
  let e := cochainEquiv A k M
  obtain ⟨sep⟩ := LeftActionModules.separation (RightModules A.X) A.X hA
  have comm (i : ℕ) (x : power A i ⟶ M.X) :
      e (i+1) (differential A k M i x) =
        MonadBar.differential (leftMonad A) (regular A) (bimodule A M) i (e i x) :=
    (e (i+1)).apply_symm_apply _
  obtain ⟨g,hg⟩ := MonadBar.exists_primitive_of_separable (leftMonad A) (regular A)
    (bimodule A M) sep n (e (n+1) f) (by rw [← comm,hf,map_zero])
  refine ⟨(e n).symm g,(e (n+1)).injective ?_⟩
  rw [comm,LinearEquiv.apply_symm_apply,hg]

/-- The Hochschild complex of a separable internal algebra is exact at all positive degrees. -/
theorem exactAt_of_separable (hA : IsSeparableAlgebraObject A.X) (n : ℕ) :
    (complex A k M).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
  intro f hf
  change ((complex A k M).d (n+1) ((n+1)+1)) f = 0 at hf
  change ∃ g, ((complex A k M).d n (n+1)) g = f
  simp only [complex,CochainComplex.of,CochainComplex.of_d] at hf ⊢
  exact exists_primitive_of_separable A k M hA n f hf

/-- EGNO Proposition 9.1.1, with arbitrary coefficients. -/
theorem isZero_homology_of_separable (hA : IsSeparableAlgebraObject A.X) (n : ℕ) :
    IsZero ((complex A k M).homology (n+1)) :=
  (exactAt_of_separable A k M hA n).isZero_homology

/-- In the Frobenius convention of EGNO, separability is invertibility of
multiplication after comultiplication. This gives the proposition in that form. -/
theorem isZero_homology_of_frobenius [ComonObj A.X] (frob : IsFrobeniusAlgebraObject A.X)
    [IsIso (ComonObj.comul (X := A.X) ≫ MonObj.mul (X := A.X))] (n : ℕ) :
    IsZero ((complex A k M).homology (n+1)) :=
  isZero_homology_of_separable A k M (CanonicalAlgebra.separable_of_comul_mul_isIso A frob) n

end CatLib.InternalHochschild
