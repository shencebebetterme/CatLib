/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:05:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ComplexLimit
public import CatLib.FusionCategory.Frobenius.FiniteBasis
public import CatLib.NumberTheory.FinitePlaceExtension
public import CatLib.NumberTheory.FinitePlaceNonarchimedean

/-! # Spherically complete extensions of finite places on ℂ

Every finite place in the divisibility test admits an extension with
the full nonnegative real value set. The same extension provides the
finite mixed-tensor lattices and scalar hypotheses for orthonormalization.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open NumberField PlacePermutation Reynolds
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {K : IntermediateField ℚ ℂ} [NumberField K]

theorem residue_prime_of_finitePlace (v : FinitePlace K) (w : AbsoluteValue ℂ ℝ≥0)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a) :
    ∃ l : ℕ, l.Prime ∧ w l < 1 := by
  obtain ⟨l, _, _, hl, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.maximalIdeal.asIdeal
  refine ⟨l, hp, ?_⟩
  have h : w ((algebraMap (𝓞 K) K (l : 𝓞 K) : K) : ℂ) < 1 := by
    rw [← NNReal.coe_lt_coe, hw, NNReal.coe_one, ← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).mpr hl
  simpa using h

theorem exists_spherical_of_finitePlace (v : FinitePlace K) :
    ∃ w : AbsoluteValue ℂ ℝ≥0, (∀ a : K, (w (a : ℂ) : ℝ) = v a) ∧
      IsNonarchimedean w ∧ HasSphericalCompleteness w ∧ Function.Surjective w := by
  obtain ⟨w, hw⟩ := exists_absoluteValue_of_finitePlace K v
  obtain ⟨l, hp, hl⟩ := residue_prime_of_finitePlace v w hw
  have hu : 1 < w (l : ℂ)⁻¹ := by
    rw [map_inv₀, one_lt_inv₀ (w.pos (Nat.cast_ne_zero.mpr hp.ne_zero))]
    exact hl
  let : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable
  obtain ⟨a, ha, h⟩ := UltraLimit.complex_spherical w K (nonarchimedean_of_finitePlace v w hw) hu
  exact ⟨a, fun x => (congrArg NNReal.toReal (ha x)).trans (hw x), h⟩

theorem integral_basis_at_place (v : FinitePlace K) (w : AbsoluteValue ℂ ℝ≥0)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a)
    {I S : Type*} [Fintype I] [Fintype S] {d : I → ℕ} {p q : S → I → ℕ}
    {x : Entry d p q → ℂ} (hx : Contractions w x) :
    ∃ a : GroupTuple d ℂ, ∀ z, w (act p q a x z) ≤ 1 := by
  obtain ⟨l, hp, hl⟩ := residue_prime_of_finitePlace v w hw
  exact integral_basis (nonarchimedean_of_finitePlace v w hw) hp hl hx

end CatLib.Frobenius
