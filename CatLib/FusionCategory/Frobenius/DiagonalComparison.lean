/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:40:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullComparison
public import CatLib.FusionCategory.Frobenius.ColorModel
public import CatLib.TensorCategory.Ribbon.RibbonPivotal

/-! # Hochschild comparison for the diagonal of a modular category

Work in any small braided model of the product with the reverse
braiding. Reindex the diagonal colors by a finite type. The proof
gives surjectivity on every sufficiently large multidegree of the
actual third invariant bar homology, for every pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid Hochschild
open scoped IndTensor
attribute [local instance] Abelian.hasFiniteBiproducts tensorLeft_isLeftAdjoint_ind
    tensorRight_isLeftAdjoint_ind homologyModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace ColoredBraid.Dilation
variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) (p : PivotalStructure C)

/-- The n = 3 case of Proposition 3.1. -/
def HighThree : Prop :=
  ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
    space (onHomology F p 3) c ≤
      LinearMap.range (Bar.mapThree (total (⨁ F)) (indRotation p)).hom

end ColoredBraid.Dilation

namespace FullFiber
attribute [local instance] fusionProductCategory reverseProductBraiding
variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) (nd : IsMugerNondegenerate M)
local notation "K" => FusionProduct ℂ M M
local notation "F" => color ℂ (ofFusion ℂ M M)

theorem diagonal_full : FullColors F :=
  ⟨(colors_simple ℂ (ofFusion ℂ M M)).1, (colors_simple ℂ (ofFusion ℂ M M)).2,
    colors_dimension ℂ (ofFusion ℂ M M)⟩

section
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : FusionProduct ℂ M M ≌ C) [e.functor.Linear ℂ] [e.functor.Braided] [e.inverse.Braided]
    {J : Type} [Fintype J] (σ : J ≃ SimpleClass M)
include r nd

theorem diagonal_localLifting (p : PivotalStructure C) :
    Dilation.LocalLifting (modelColors F e σ) p := by
  let := Functor.additive_of_preserves_binary_products e.functor
  exact Dilation.localLifting_of_colors _ p
    (IsMugerNondegenerate.of_equivalence e.functor (reverseProduct_nondegenerate ℂ M nd))
    (pulledTwist e.inverse (reverseProductTwist ℂ M r))
    (model_twist F e σ _ (reverseProductTwist_colors ℂ M r))
    (model_full F e σ (diagonal_full M))

theorem diagonal_comparison (p : PivotalStructure C) :
    Dilation.HighThree (modelColors F e σ) p :=
  Dilation.high_comparison _ p (diagonal_localLifting M r nd e σ p)

end

include r nd in
theorem exists_diagonal_comparison :
    ∃ (C : Type) (_ : SmallCategory C) (_ : FusionCategory ℂ C) (_ : BraidedCategory C)
      (e : K ≌ C), e.functor.Linear ℂ ∧ Nonempty e.functor.Braided ∧
        ∃ p : PivotalStructure C,
          Dilation.HighThree (modelColors F e (Fintype.equivFin (SimpleClass M)).symm) p := by
  obtain ⟨C,hC,hf,hb,e,hl,⟨he⟩,⟨hi⟩⟩ := exists_small_braided K
  let p := (pulledTwist e.inverse (reverseProductTwist ℂ M r)).toPivotal
  exact ⟨C,hC,hf,hb,e,hl,⟨he⟩,p,diagonal_comparison M r nd e _ p⟩

end FullFiber
end CatLib.Frobenius
