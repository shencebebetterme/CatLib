/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:59:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullSupport
public import CatLib.FusionCategory.Frobenius.ReverseProductTwist

/-! # The open set of Lemma 2.4 for a modular input category

Use the concrete Deligne product with the reverse braiding on its
second factor. Nondegeneracy and the twist condition are consequences
of the input modular category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open BraidCoinvariants ColoredBraid
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) (nd : IsMugerNondegenerate M)

local notation "P" => FusionProduct ℂ M M
local notation "T" => ofFusion ℂ M M
local notation "F" => color ℂ T
local notation "Q" => (⨁ F)

include r nd

/-- The finite fibers of the diagonal braid coinvariant algebra are
Lagrangian at every closed point off the full-content zero locus. -/
theorem modular_lagrangian (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal]
    (ha : ¬ fullIdeal F ≤ m) :
    IsIso (fiberModel Q m).generator ∧ IsLagrangianAlgebra ℂ (fiberModel Q m).A :=
  lagrangian T (reverseProduct_nondegenerate ℂ M nd) (reverseProductTwist ℂ M r)
    (reverseProductTwist_colors ℂ M r) m ha (fiberModel Q m)

/-- The degree-one isomorphism of Lemma 2.4 on each simple column. -/
theorem modular_localized_simple (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal]
    (ha : ¬ fullIdeal F ≤ m) (U : P) [Simple U] :
    Function.Bijective (LocalizedModule.map m.primeCompl (degreeOne Q U)) :=
  localized_simple T (reverseProduct_nondegenerate ℂ M nd) (reverseProductTwist ℂ M r)
    (reverseProductTwist_colors ℂ M r) m ha U

end CatLib.Frobenius.FullFiber
