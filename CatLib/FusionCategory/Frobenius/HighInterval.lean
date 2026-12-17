/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:48:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalFaces
public import CatLib.FusionCategory.Frobenius.IndTwist
public import CatLib.FusionCategory.Frobenius.FullComparison

/-! # Vanishing on a four-point block in high content

The period is a functional on the full invariant chain space. A block
only needs a map to that space intertwining the two specified inertia
loops with pair twists. The two endpoint equations need not be assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonObj groupCohomology
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

namespace Hochschild
variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Preadditive C] {k : Type} [Field k] [Linear k C] (δ : B ⊗ B ⟶ B ⊗ B)
    (ξ : ChainsThree B →ₗ[k] k)

def IntervalTrivial : Prop :=
  ∀ {G V : Type} [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (embed : V →ₗ[k] ChainsThree B)
    (g₀ g₁ : G) (frames : Set G),
    Subgroup.closure (Insert.insert g₀ (Insert.insert g₁ frames)) = ⊤ →
    (∀ x, embed (ρ g₀ x) = embed x ≫ twistZero B δ) →
    (∀ x, embed (ρ g₁ x) = embed x ≫ twistOne B δ) →
    ∀ b : cocycles₁ (Rep.of ρ.dual), frames ⊆ TwistQuotient.kernel b →
    b g₀ = 0 → b g₁ = (ξ.comp embed) - ρ.dual g₁ (ξ.comp embed) →
    H1π (Rep.of ρ.dual) b = 0

theorem interval_of_endpoints (p : Rotation k C)
    (hδ : δ ≫ μ[B] = μ[B])
    (hs : ∀ z : 𝟙_ C ⟶ (B ⊗ B) ⊗ (B ⊗ B), z ≫ δ ▷ (B ⊗ B) = z ≫ (B ⊗ B) ◁ δ)
    (φ : (𝟙_ C ⟶ (B ⊗ B) ⊗ B) →ₗ[k] k)
    (he : ∀ f : ChainsThree B,
      ξ f = (φ (f ≫ μ[B] ▷ B ▷ B) + φ (f ≫ right B (B ⊗ B))) -
        (φ (f ≫ right B B ▷ B) + φ (p.rot ((B ⊗ B) ⊗ B) B f ≫ extend B (extend B μ[B])))) :
    IntervalTrivial B δ ξ := by
  intro G V _ _ _ ρ embed g₀ g₁ frames gen h₀ h₁
  apply interval_vanishing B p ρ embed g₀ g₁ frames gen _ _ ξ φ he
  · intro x
    rw [h₀, atZero_fixed B δ hδ hs]
  · intro x
    rw [h₁, atOne_fixed B δ hδ hs]

end Hochschild

namespace ColoredBraid.Dilation
open CategoryTheory.Limits Hochschild BraidCoinvariants BraidCoinvariants.IndAlgebra FullFiber
attribute [local instance] Abelian.hasFiniteBiproducts tensorLeft_isLeftAdjoint_ind
    tensorRight_isLeftAdjoint_ind homologyModule
variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [Limits.HasBiproduct F]
    (p : PivotalStructure C) (t : BraidingTwist C)
local notation "Q" => (⨁ F)
local notation "B" => total (⨁ F)

def HighIntervals : Prop :=
  ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
    ∀ ξ : ChainsThree B →ₗ[ℂ] ℂ,
    (∀ i (x : ChainsThree B), ξ ((onChains F p i).f 3 x) = (2 : ℂ) ^ c i • ξ x) →
    (∀ f : ChainsFour B,
      ξ (f ≫ μ[B] ▷ B ▷ B ▷ B) - ξ (f ≫ right B B ▷ B ▷ B) +
      ξ (f ≫ right B (B ⊗ B) ▷ B) - ξ (f ≫ right B ((B ⊗ B) ⊗ B)) +
      ξ ((indRotation p).rot (((B ⊗ B) ⊗ B) ⊗ B) B f ≫
        extend B (extend B (extend B μ[B]))) = 0) →
    (∀ a b c d : 𝟙_ (Ind C) ⟶ B, ξ (Hochschild.pair (Hochschild.pair (Hochschild.pair a b) c) d) = 0) →
    IntervalTrivial B (indTwist t (B ⊗ B)) ξ

theorem high_intervals (nd : IsMugerNondegenerate C)
    (ht : t.θ.hom.app Q = 𝟙 Q) (hc : FullColors F) (hs : Slides t) :
    HighIntervals F p t := by
  obtain ⟨b,hb⟩ := period_endpoints_of_colors F p nd t ht hc
  refine ⟨b,fun c h ξ he h₄ hR => ?_⟩
  obtain ⟨φ,hφ⟩ := hb c h ξ he h₄ hR
  exact interval_of_endpoints B _ ξ (indRotation p) (indTwist_product t Q ht)
    (indTwist_slide t hs _ _) φ hφ

end ColoredBraid.Dilation
end CatLib.Frobenius
