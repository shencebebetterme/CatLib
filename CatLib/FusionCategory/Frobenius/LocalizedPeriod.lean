/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:29:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HighDegree
public import CatLib.FusionCategory.Frobenius.LocalizedCokernel
public import CatLib.FusionCategory.Frobenius.HochschildPeriod

/-! # From local surjectivity to a supported Hochschild period

The commutative algebra part of Proposition 3.1 and its application to
degree three. The finite generation and localized comparison for the
graded ind-algebra are separate obligations.
-/

public section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    {k R : Type*} [Field k] [CommRing R] [Algebra k R] [IsJacobsonRing R]
    [IsNoetherianRing R] (d : J → I → ℕ) (x : J → R) (a : Ideal R)
    (inside : ∀ b : J → ℕ, (∀ i, 0 < degree d b i) → (∏ j, x j ^ b j) ∈ a)
    (s : L → I → ℕ)

include inside in
/-- The high-degree conclusion applies to any homological degree.
Only local surjectivity on the indicated open set is used. -/
theorem high_degree_of_localization {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N] [Module.Finite R N]
    (y : L → N) (f : M →ₗ[R] N) (piece : (I → ℕ) → Submodule k N)
    (gen : GeneratedInDegrees d x s y piece)
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], ¬ a ≤ m →
      Function.Surjective (LocalizedModule.map m.primeCompl f)) :
    ∃ bound : ℕ, ∀ α, (∀ i, bound ≤ α i) →
      piece α ≤ (LinearMap.range f).restrictScalars k := by
  obtain ⟨h, kill⟩ := exists_power_smul_mem_range f a hloc
  exact high_degree_of_annihilator d x a inside s y f piece gen h kill

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) (B : C) [MonObj B] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C]

include inside in
/-- For any R-linear model of the comparison, a period supported in
high content factors through the Hochschild boundary. -/
theorem period_factors_of_localization [Module R (OrdinaryHomologyThree B k)]
    [Module R (HomologyThree p B k)] [IsScalarTower k R (HomologyThree p B k)]
    [Module.Finite R (HomologyThree p B k)]
    (y : L → HomologyThree p B k)
    (f : OrdinaryHomologyThree B k →ₗ[R] HomologyThree p B k)
    (hf : ∀ z, f z = compareHomologyThree p B k z)
    (piece : (I → ℕ) → Submodule k (HomologyThree p B k))
    (gen : GeneratedInDegrees d x s y piece)
    (hloc : ∀ (m : Ideal R) [m.IsMaximal], ¬ a ≤ m →
      Function.Surjective (LocalizedModule.map m.primeCompl f)) :
    ∃ bound : ℕ, ∀ α, (∀ i, bound ≤ α i) →
      ∀ P : cycles p B k →ₗ[k] cycles p B k, (∀ z, Submodule.Quotient.mk (P z) ∈ piece α) →
      ∀ ξ : ChainsThree B →ₗ[k] k, ξ.comp (boundaryFour p B k) = 0 →
      ξ.comp (compareThree B k) = 0 → (∀ z : cycles p B k, ξ (P z) = ξ z) →
      ∃ φ : (𝟙_ C ⟶ (B ⊗ B) ⊗ B) →ₗ[k] k, ξ = φ.comp (boundaryThree p B k) := by
  obtain ⟨N, hN⟩ := high_degree_of_localization d x a inside s y f piece gen hloc
  refine ⟨N, fun α hα P hP ↦ period_factors_supported p B k P ?_⟩
  intro z
  obtain ⟨b, hb⟩ := hN α hα (hP z)
  exact ⟨b, (hf b).symm.trans hb⟩

end CatLib.Frobenius.Hochschild
