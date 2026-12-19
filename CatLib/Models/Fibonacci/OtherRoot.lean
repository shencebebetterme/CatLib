/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:35:29 +08:00
-/
module

public import CatLib.Models.Fibonacci.Dimension
public import CatLib.Modular.MugerCriterion
public import CatLib.FusionCategory.Witt.Galois
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.NumberTheory.FixedIntegers

/-! # The other Galois conjugate of the Fibonacci category -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem conjugate_root (d : ℂ) (int : IsIntegral ℤ d)
    (eq : d ^ 2 - 5 * d + 5 = 0) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ d ≠ d ∧ d * σ d = 5 ∧ ∀ n : ℕ, d ^ 2 ≠ n := by
  have moves : ¬ ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ d = d := by
    intro fixed
    obtain ⟨n,rfl⟩ := integer_of_fixed_complex int fixed
    have h : n ^ 2 - 5 * n + 5 = 0 := by exact_mod_cast eq
    have cases : n ≤ 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
    rcases cases with h'|h'|h'|h' <;> nlinarith
  obtain ⟨σ,ne⟩ := not_forall.mp moves
  have eq' : σ d ^ 2 - 5 * σ d + 5 = 0 := by simpa [map_ofNat] using congrArg σ eq
  refine ⟨σ, ne, sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr ne)), ?_⟩
  · linear_combination d * eq' - (σ d) * eq
  · intro n hn
    have hσ : σ d ^ 2 = (n : ℂ) := by simpa using congrArg σ hn
    apply ne
    linear_combination (hn - hσ + eq' - eq) * (-1 / 5)


/-- Changing the scalar action moves the intrinsic dimension while
preserving the Frobenius–Perron dimension and the spherical pivot. -/
theorem other_root (X : Witt.Model ℂ) (pu : IsPseudoUnitary X.C)
    (poly : let D := fusionGlobalFPDim (C := X.C) ℂ
            D ^ 2 - 5 * D + 5 = 0) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, AdmitsSphericalStructure (X.conjugate σ.toRingEquiv).C ∧
      ¬ IsPseudoUnitary (X.conjugate σ.toRingEquiv).C := by
  let d := fusionGlobalFPDim (C := X.C) ℂ
  have int : IsIntegral ℤ (d : ℂ) :=
    (fusionGlobalFPDim_isIntegral (C := X.C) ℂ).map Complex.ofRealHom.toIntAlgHom
  have eq : (d : ℂ) ^ 2 - 5 * d + 5 = 0 := by exact_mod_cast poly
  obtain ⟨σ,ne,_⟩ := conjugate_root d int eq
  let := SimpleClass.fintype ℂ X.C
  have sph := IntrinsicSphericalization.spherical_of_pseudoUnitary (C := X.C) pu
  refine ⟨σ,sph,?_⟩
  let Y := X.conjugate σ.toRingEquiv
  rintro ⟨w,hw⟩
  obtain ⟨s,hs⟩ := pu
  have hY : categoricalDimOfIso (D := Y.C) ℂ w =
      σ (categoricalDimOfIso (D := X.C) ℂ w) := conjugate_categoricalDim (C := X.C) σ.toRingEquiv w
  have hF : fusionGlobalFPDim (C := Y.C) ℂ = d := conjugate_globalFPDim (C := X.C) σ.toRingEquiv
  rw [hY,hF,categoricalDimOfIso_independent (C := X.C) ℂ w s,hs] at hw
  exact ne hw

end CatLib.Fibonacci
