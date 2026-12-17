/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:07:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AllDegreeMiddle
public import CatLib.FusionCategory.Frobenius.AllDegreeRange
public import CatLib.FusionCategory.Frobenius.AllDegreeSupport

/-! # Proposition 3.1 for the invariant algebra of braid coinvariants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonObj Limits HomologicalComplex Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

namespace ColoredBraid.Dilation
open BraidCoinvariants BraidCoinvariants.IndAlgebra FullFiber
attribute [local instance] Abelian.hasFiniteBiproducts tensorLeft_isLeftAdjoint_ind
    tensorRight_isLeftAdjoint_ind homologyModule bimodAbelian Rotation.trace_additive

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C) (nd : IsMugerNondegenerate C) (t : BraidingTwist C)
    (ht : t.θ.hom.app (⨁ F) = 𝟙 (⨁ F)) (hc : FullColors F)
local notation "Q" => (⨁ F)
local notation "B" => total (⨁ F)
local notation "N" => ordinaryTraceSpace (⨁ F) p

include nd ht hc in
/-- In every fixed homological degree, classes of sufficiently high
content lift through the traced middle bar. -/
theorem high_middle_image (n : ℕ) :
    ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
      ∀ z ∈ space (onHomology F p n) c, z ∈ N n :=
  high_of_middle F p nd t ht hc n (N n) (ordinaryTraceSpace_local Q p n)

include nd ht hc in
/-- Proposition 3.1. For each fixed n, every sufficiently high multihomogeneous
class is the image of an ordinary Hochschild class under unit insertion. -/
theorem proposition31 (n : ℕ) :
    ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
      space (onHomology F p n) c ≤
        LinearMap.range (homologyMap (Bar.insertion B (indRotation p)) n).hom := by
  obtain ⟨b,hb⟩ := high_middle_image F p nd t ht hc n
  refine ⟨b,fun c hc z hz => ?_⟩
  exact Bar.insert_range_of_trace B (indRotation p) n
    (invariantPart_mem (R := InvariantAlgebra Q) (hb c hc z hz))

end ColoredBraid.Dilation
end CatLib.Frobenius
