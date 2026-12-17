/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:44:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarTrace
public import CatLib.FusionCategory.Frobenius.IndTrace

/-! # Derived trace computes invariant Hochschild homology

All tensor powers in the ind-completion are projective as underlying
objects. The two-sided bar comparison therefore applies to the infinite
braid coinvariant algebra without a finiteness restriction on its powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory Limits
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (p : PivotalStructure C) (B : Ind C) [MonObj B]

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  bimodAbelian Rotation.trace_additive ind_resolutions

/-- Ordered invariant chains with the regular coefficient. -/
abbrev indComplex : ChainComplex (ModuleCat ℂ) ℕ :=
  Bar.invariantComplex B (indRotation p) (Bimod.regular (Mon.mk B))

/-- All degrees of the invariant Hochschild complex compute the derived trace. -/
def indHomologyIso (n : ℕ) : (indComplex p B).homology n ≅ derivedTrace p B n :=
  let P := Bar.resolution B (fun i => ind_projective ℂ (Bar.middle B i))
  (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) n).mapIso
    (Bar.comparison B (indRotation p) (Bimod.regular (Mon.mk B))) ≪≫
      (derivedTraceIso p B P n).symm

open BraidCoinvariants.IndAlgebra

/-- The homological identification used in Proposition 3.1. -/
abbrev coinvariant_homology (X : C) (n : ℕ) :
    (indComplex p (total X)).homology n ≅ derivedTrace p (total X) n :=
  indHomologyIso p (total X) n

end CatLib.Frobenius.Hochschild
