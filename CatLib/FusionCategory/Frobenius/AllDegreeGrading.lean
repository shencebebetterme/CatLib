/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:35:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AllDegreeComparison
public import CatLib.FusionCategory.Frobenius.AllDegreeDilation
public import CatLib.FusionCategory.Frobenius.AllDegreeSurjection

/-! # Proposition 3.1 on individual multidegrees

Both Hochschild homologies split into simultaneous eigenspaces of the
color dilations. Equivariance of insertion lets us take the component of
a lifting class in exactly the prescribed multidegree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory Limits HomologicalComplex Hochschild
open BraidCoinvariants BraidCoinvariants.IndAlgebra FullFiber
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C)
local notation "B" => total (⨁ F)
local notation "A" => Bar.ordinaryComplex (total (⨁ F)) (indRotation p)
local notation "j" => Bar.insertion (total (⨁ F)) (indRotation p)

def ordinaryDilation (i : I) : A ⟶ A :=
  restrictChains j (Bar.insertChains_injective B) (onChains F p i)
    (tensorAction B (scale F i)) (insert_tensorAction B (scale F i))

def onOrdinaryHomology (n : ℕ) (i : I) : Module.End ℂ ((A).homology n) :=
  (homologyMap (ordinaryDilation F p i) n).hom

theorem spans_ordinaryHomology (n : ℕ) : Spans (onOrdinaryHomology F p n) :=
  spans_chain_homology (ordinaryDilation F p) n
    (spans_tensorAction B (scale F) (spans_columns F (𝟙_ C)) n)

theorem insertion_equivariant (n : ℕ) (i : I) (z : (A).homology n) :
    (homologyMap j n).hom (onOrdinaryHomology F p n i z) =
      onHomology F p n i ((homologyMap j n).hom z) :=
  restrictChains_homology j (Bar.insertChains_injective B) (onChains F p i)
    (tensorAction B (scale F i)) (insert_tensorAction B (scale F i)) n z

/-- Proposition 3.1 in its multigraded form. Each sufficiently high
content component is the image of the very same component of ordinary
Hochschild homology, in every fixed homological degree. -/
theorem proposition31_graded (nd : IsMugerNondegenerate C) (t : BraidingTwist C)
    (ht : t.θ.hom.app (⨁ F) = 𝟙 (⨁ F)) (hc : FullColors F) (n : ℕ) :
    ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
      (space (onOrdinaryHomology F p n) c).map (homologyMap j n).hom =
        space (onHomology F p n) c := by
  obtain ⟨b,hb⟩ := proposition31 F p nd t ht hc n
  exact ⟨b,fun c h => map_space_eq _ _ (spans_ordinaryHomology F p n)
    (spans_homology_all F p n) _ (insertion_equivariant F p n) c (hb c h)⟩

end CatLib.Frobenius.ColoredBraid.Dilation
