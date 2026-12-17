/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:35:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleColors
public import CatLib.FusionCategory.Frobenius.LocalSeparablePoint

/-! # Degree three of the high-content comparison

The color, dimension and twist conditions imply the local hypotheses
at all relevant maximal ideals. No local lifting, exactness, or
separability input remains in this comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory MonObj Limits BraidCoinvariants BraidCoinvariants.IndAlgebra
open FullFiber Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts tensorLeft_isLeftAdjoint_ind
    tensorRight_isLeftAdjoint_ind homologyModule

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C) (nd : IsMugerNondegenerate C) (t : BraidingTwist C)
    (ht : t.θ.hom.app (⨁ F) = 𝟙 (⨁ F)) (hc : FullColors F)
local notation "Q" => (⨁ F)
local notation "B" => total (⨁ F)
local notation "φ" => Bar.mapThree (total (⨁ F)) (indRotation p)
include nd ht hc

theorem localLifting_of_colors : LocalLifting F p :=
  localLifting_of_lemma24 p F (fun m _ => simple_lemma24 F nd t ht hc m)

/-- Proposition 3.1 in the degree used by the period argument. -/
theorem high_comparison_of_colors :
    ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
      space (onHomology F p 3) c ≤ LinearMap.range (φ).hom :=
  high_comparison F p (localLifting_of_colors F p nd t ht hc)

/-- A high-content functional satisfying the period identities admits
the endpoint formula. Only the geometric identities remain to be supplied. -/
theorem period_endpoints_of_colors :
    ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
      ∀ ξ : ChainsThree B →ₗ[ℂ] ℂ,
      (∀ i (x : ChainsThree B), ξ ((onChains F p i).f 3 x) = (2 : ℂ) ^ c i • ξ x) →
      (∀ f : ChainsFour B,
        ξ (f ≫ μ[B] ▷ B ▷ B ▷ B) - ξ (f ≫ right B B ▷ B ▷ B) +
        ξ (f ≫ right B (B ⊗ B) ▷ B) - ξ (f ≫ right B ((B ⊗ B) ⊗ B)) +
        ξ ((indRotation p).rot (((B ⊗ B) ⊗ B) ⊗ B) B f ≫
          extend B (extend B (extend B μ[B]))) = 0) →
      (∀ a b c d : 𝟙_ (Ind C) ⟶ B, ξ (pair (pair (pair a b) c) d) = 0) →
      ∃ ψ : (𝟙_ (Ind C) ⟶ (B ⊗ B) ⊗ B) →ₗ[ℂ] ℂ, ∀ f : ChainsThree B,
        ξ f = (ψ (f ≫ μ[B] ▷ B ▷ B) + ψ (f ≫ right B (B ⊗ B))) -
          (ψ (f ≫ right B B ▷ B) +
            ψ ((indRotation p).rot ((B ⊗ B) ⊗ B) B f ≫ extend B (extend B μ[B]))) :=
  high_period_endpoints F p (localLifting_of_colors F p nd t ht hc)

end CatLib.Frobenius.ColoredBraid.Dilation
