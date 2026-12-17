/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:47:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalCycles
public import CatLib.FusionCategory.Frobenius.ComparisonImage
public import CatLib.FusionCategory.Frobenius.ColorPeriod

/-! # High-content comparison and the period in degree three

For the braid algebra there are no separate finiteness, grading or
support hypotheses. Local lifting gives surjectivity with a bound
uniform in the multidegree and independent of the period.
`FullComparison` supplies local lifting under the color, dimension and twist conditions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory MonObj Limits BraidCoinvariants BraidCoinvariants.IndAlgebra
open Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C)
local notation "Q" => (⨁ F)
local notation "B" => total (⨁ F)
local notation "R" => InvariantAlgebra (⨁ F)
local notation "H" => homologySpace F p 3
local notation "φ" => Bar.mapThree (total (⨁ F)) (indRotation p)

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  homologyModule

/-- Degree three of Proposition 3.1 reduced to local lifting on cycles. -/
theorem high_comparison (hl : LocalLifting F p) :
    ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
      space (onHomology F p 3) c ≤ LinearMap.range (φ).hom := by
  let L := comparisonImage Q p
  have hloc (m : Ideal R) [m.IsMaximal] (hm : ¬ fullIdeal F ≤ m) :
      Function.Surjective (LocalizedModule.map m.primeCompl L.subtype) :=
    Bar.local_surjective L m.primeCompl ((localLifting_iff F p).mp hl m hm)
  obtain ⟨b,hb⟩ := high_degree_image F p 3 L.subtype hloc
  refine ⟨b,fun c hc z hz => ?_⟩
  have h := hb c hc z hz
  rw [Submodule.range_subtype] at h
  exact h

/-- The application in §4.4. The eigenvalue of the period is tested by
scaling a single color at a time across all four slots. -/
theorem high_period_endpoints (hl : LocalLifting F p) :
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
            ψ ((indRotation p).rot ((B ⊗ B) ⊗ B) B f ≫ extend B (extend B μ[B]))) := by
  obtain ⟨b,hb⟩ := high_comparison F p hl
  refine ⟨b,fun c hc ξ he h₄ hR => ?_⟩
  exact Bar.period_endpoints B (indRotation p) _ (hb c hc) ξ
    (supported_of_eigen B (indRotation p) (onChains F p)
      (spans_word F 3 (𝟙_ C)) c ξ he) h₄ hR

end CatLib.Frobenius.ColoredBraid.Dilation
