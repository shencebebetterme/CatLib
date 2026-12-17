/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:45:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreePeriods
public import CatLib.FusionCategory.Frobenius.DiagonalInterval

/-! # High-content rigidity from the boundary and period data in §4

The three identities on each period are support in the indicated content,
the pentagon and vanishing on separate invariant columns. One functional
must supply the interval data on all four-valent slices of a class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonObj Limits groupCohomology Boundary
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

namespace ColoredBraid.Dilation
open Hochschild BraidCoinvariants BraidCoinvariants.IndAlgebra FullFiber
attribute [local instance] Abelian.hasFiniteBiproducts tensorLeft_isLeftAdjoint_ind
    tensorRight_isLeftAdjoint_ind homologyModule
variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [Limits.HasBiproduct F]
    (p : PivotalStructure C) (t : BraidingTwist C)
local notation "B" => total (⨁ F)

structure Period (c : I → ℕ) where
  integral : ChainsThree B →ₗ[ℂ] ℂ
  support : ∀ i (x : ChainsThree B),
    integral ((onChains F p i).f 3 x) = (2 : ℂ) ^ c i • integral x
  pentagon : ∀ f : ChainsFour B,
    integral (f ≫ μ[B] ▷ B ▷ B ▷ B) - integral (f ≫ right B B ▷ B ▷ B) +
    integral (f ≫ right B (B ⊗ B) ▷ B) - integral (f ≫ right B ((B ⊗ B) ⊗ B)) +
    integral ((indRotation p).rot (((B ⊗ B) ⊗ B) ⊗ B) B f ≫
      extend B (extend B (extend B μ[B]))) = 0
  ordinary : ∀ a b d e : 𝟙_ (Ind C) ⟶ B,
    integral (Hochschild.pair (Hochschild.pair (Hochschild.pair a b) d) e) = 0

def HasPeriods (c : I → ℕ) {G : Type} [Group G] {Γ : ℕ → Type} [∀ m, Group (Γ m)]
    (D : Clutching Γ) {n : ℕ} (base : Γ n →* G) (A : Rep.{0} ℂ G) : Prop :=
  ∀ b : cocycles₁ A, ∃ ξ : Period F p c,
    ∀ f : Γ 4 →* G, Slice D base f →
      Coordinates B (indTwist t (B ⊗ B)) ξ.integral b f

def HighRigidity : Prop :=
  ∃ m : ℕ, ∀ c : I → ℕ, (∀ i, m ≤ c i) →
    ∀ {G H : Type} [Group G] [Group H] [Finite H]
      {Γ : ℕ → Type} [∀ s, Group (Γ s)] [Finite (Γ 3)] (D : Clutching Γ)
      {n : ℕ} (base : Γ n →* G), 3 ≤ n →
      ∀ q : G →* H, q.ker ≤ base.range →
      ∀ A : Rep.{0} ℂ G, Detects D base A → HasPeriods F p t c D base A →
        Subsingleton (H1 A)

theorem rigidity_of_intervals (h : HighIntervals F p t) : HighRigidity F p t := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,?_⟩
  intro c hc G H _ _ _ Γ _ _ D n base hn q cover A d periods
  have vanishes (x : H1 A) : x = 0 := by
    refine H1_induction_on x fun b => ?_
    obtain ⟨ξ,coords⟩ := periods b
    exact Boundary.class_zero D base B (indTwist t (B ⊗ B)) hn q cover d b ξ.integral
      (hm c hc ξ.integral ξ.support ξ.pentagon ξ.ordinary) coords
  exact ⟨fun x y => (vanishes x).trans (vanishes y).symm⟩

end ColoredBraid.Dilation

namespace FullFiber
open DeligneTensorProduct ColoredBraid
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) (nd : IsMugerNondegenerate M)
    {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : FusionProduct ℂ M M ≌ C) [e.functor.Linear ℂ] [e.functor.Braided] [e.inverse.Braided]
    {J : Type} [Fintype J] (σ : J ≃ SimpleClass M)
local notation "F" => color ℂ (ofFusion ℂ M M)

include nd in
theorem diagonal_rigidity (p : PivotalStructure C) :
    Dilation.HighRigidity (modelColors F e σ) p
      (pulledTwist e.inverse (reverseProductTwist ℂ M r)) :=
  Dilation.rigidity_of_intervals _ _ _ (diagonal_intervals M r nd e σ p)

end FullFiber
end CatLib.Frobenius
