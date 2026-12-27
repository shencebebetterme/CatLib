/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Schur
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarSchur
public import CatLib.FusionCategory.Unitarity.Linear.CStarTensor

@[expose] public section
open CatLib
/-! # Semisimple C*-categories in the toolkit -/

universe v u

open CategoryTheory

namespace CatLib.TensorCategory

open DaggerCategory

variable (D : Type u) [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D] [DaggerLinear D]

/-- A category that is semisimple, locally finite and satisfies the two positivity laws is a
semisimple C*-category. -/
theorem IsSemisimpleCStarCategory.of_isCStarCat [AdmitsLocallyFinite ℂ D] [HasSimpleBiproducts D]
    [PositiveDagger D] : IsSemisimpleCStarCategory D where
  toAdmitsCStarNorm := (AdmitsCStarNorm.iff_seminorms D).mpr
    ⟨PositiveDagger.cstarPositive, exists_cstarSeminorm⟩
  hasFiniteBiproducts := AdmitsLocallyFinite.hasFiniteBiproducts ℂ D
  exists_simples_biproduct X := by
    obtain ⟨n, S, b, hS, hb, hX⟩ := HasSimpleBiproducts.decompose X
    exact ⟨n, S, b, fun i => (have := hS i; bijective_algebraMap_end_of_simple' (S i)), hb, hX⟩

/-- Objectwise finite semisimplicity suffices. No bound on the number of
simple classes is needed. -/
theorem IsSemisimpleCStarCategory.ofExisting (C : Type*) [Category* C] [Abelian C]
    [Linear ℂ C] [DaggerCategory C] [DaggerLinear C] [PositiveDagger C] [LocallyFinite ℂ C]
    (s : ∀ X : C, IsFiniteSemisimple X) : IsSemisimpleCStarCategory C := by
  let := AdmitsLocallyFinite.ofExisting (C := C) ℂ
  let := HasSchurDecomposition.ofAbelian s
  exact IsSemisimpleCStarCategory.of_isCStarCat C

/-- An algebraic unitary fusion datum supplies complete norms for its
specified dagger, so no transport of tensor or braiding is needed. -/
theorem IsUnitaryFusion.admitsCStarNorm [MonoidalCategory D] [AdmitsFusion ℂ D]
    [IsUnitaryFusion D] : AdmitsCStarNorm D := by
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := D)
  exact (IsSemisimpleCStarCategory.of_isCStarCat D).toAdmitsCStarNorm

end CatLib.TensorCategory
