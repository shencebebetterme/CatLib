/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:40:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AllDegreeImage

/-! # The localized middle image for the ordinary inner slots -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (p : PivotalStructure C) (n : ℕ)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
    homologyModule

def ordinaryTraceSpace : Submodule R ((indComplex p B).homology n) :=
  middleImage X p n (Bar.ordinaryMiddle B) (Bar.ordinaryInclusion B)

theorem ordinaryTraceSpace_local (S : Submonoid R)
    (he : MiddleExactAt X S) (hs : SplitAt X S) :
    ∃ s : S, ∀ z : (indComplex p B).homology n, s.val • z ∈ ordinaryTraceSpace X p n :=
  middleImage_local X p n (Bar.ordinaryMiddle B) (Bar.ordinaryInclusion B) S he hs

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
