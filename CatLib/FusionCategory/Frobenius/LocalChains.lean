/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:21:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Lemma24
public import CatLib.FusionCategory.Frobenius.OrderedLocalization
public import CatLib.FusionCategory.Frobenius.GradedSupport

/-! # Localization of the coefficient slot for modular categories

In the bar complex only the coefficient slot is initially localized.
The remaining slots are the ordered words of the original graded
algebra. Lemma 2.4 makes the coefficient free on Q over the local ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open BraidCoinvariants ColoredBraid Ordered
open scoped TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- Comparison type for the localized first slot. -/
abbrev CoefficientEquiv {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (S : Submonoid (InvariantAlgebra X)) {I : Type*} [DecidableEq I] (Y : I → C) :=
  LocalizedModule S (Chains X Y) ≃ₗ[Localization S]
    DirectSum I fun i => Localization S ⊗[ℂ] (𝟙_ C ⟶ X ⊗ Y i)

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) (nd : IsMugerNondegenerate M)

local notation "P" => FusionProduct ℂ M M
local notation "F" => color ℂ (ofFusion ℂ M M)
local notation "Q" => (⨁ F)

/-- For an arbitrary family of ordered tails, the degree-one comparison
identifies the localized coefficient slot with the diagonal generator. -/
def localChains (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal]
    (ha : ¬ fullIdeal F ≤ m) {I : Type*} [DecidableEq I] (Y : I → P) :
    CoefficientEquiv Q m.primeCompl Y :=
  localInvariants Q Y m.primeCompl (modular_free M r nd m ha)

/-- In degree three the tail consists of three ordered slots. -/
def localChainsThree (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal]
    (ha : ¬ fullIdeal F ≤ m) :
    CoefficientEquiv Q m.primeCompl
      (fun i : ℕ × ℕ × ℕ => (obj Q i.1 ⊗ obj Q i.2.1) ⊗ obj Q i.2.2) :=
  localChains M r nd m ha _

end CatLib.Frobenius.FullFiber
