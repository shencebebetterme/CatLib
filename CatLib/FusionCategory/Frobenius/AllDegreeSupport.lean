/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:22:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullComparison

/-! # The support argument for the middle-bar comparison

A common denominator outside every full-support maximal ideal suffices
for high-degree containment. Freeness and separability at these ideals
give the local bar data required by this test.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory Limits Hochschild
open BraidCoinvariants BraidCoinvariants.IndAlgebra FullFiber
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts tensorLeft_isLeftAdjoint_ind
    tensorRight_isLeftAdjoint_ind homologyModule

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C) (nd : IsMugerNondegenerate C) (t : BraidingTwist C)
    (ht : t.θ.hom.app (⨁ F) = 𝟙 (⨁ F)) (hc : FullColors F)
local notation "Q" => (⨁ F)
local notation "R" => InvariantAlgebra (⨁ F)
local notation "H" => homologySpace F p

include nd ht hc in
/-- Uniform containment in any submodule containing scalar multiples
at the points where the middle bar is locally exact and split. -/
theorem high_of_middle (n : ℕ) (L : Submodule R (H n))
    (clear : ∀ S : Submonoid R, MiddleExactAt Q S → SplitAt Q S →
      ∃ s : S, ∀ z : H n, s.val • z ∈ L) :
    ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
      ∀ z ∈ space (onHomology F p n) c, z ∈ L := by
  have hloc (m : Ideal R) [m.IsMaximal] (hm : ¬ fullIdeal F ≤ m) :
      Function.Surjective (LocalizedModule.map m.primeCompl L.subtype) := by
    obtain ⟨hf,hs⟩ := simple_lemma24 F nd t ht hc m hm
    obtain ⟨s,hs⟩ := clear m.primeCompl
      (middleExact_of_free Q _ hf) (splitAt_of_separable Q m.primeCompl hf hs)
    exact Bar.local_surjective L m.primeCompl fun z => ⟨s.val,s.property,hs z⟩
  obtain ⟨b,hb⟩ := high_degree_image F p n L.subtype hloc
  refine ⟨b,fun c hc z hz => ?_⟩
  have h := hb c hc z hz
  rw [Submodule.range_subtype] at h
  exact h

end CatLib.Frobenius.ColoredBraid.Dilation
