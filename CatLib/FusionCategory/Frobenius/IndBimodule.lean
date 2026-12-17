/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:18:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndAlgebra
public import CatLib.FusionCategory.Frobenius.IndProjective
public import CatLib.FusionCategory.Frobenius.BimoduleExact
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! # Projective presentations for the two-sided bar construction

For an algebra B in the ind-completion, the free bimodule on every
ind-object is projective. In particular this applies to the infinite
algebra of braid coinvariants.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory Limits IndTensor
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (B : Ind C) [MonObj B]

theorem tensorLeft_isLeftAdjoint_ind (Y : Ind C) : (tensorLeft Y).IsLeftAdjoint :=
  inferInstanceAs (tensorL Y).IsLeftAdjoint

theorem tensorRight_isLeftAdjoint_ind (Y : Ind C) : (tensorRight Y).IsLeftAdjoint :=
  inferInstanceAs (tensorR Y).IsLeftAdjoint

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind

theorem ind_free_projective (V : Ind C) : Projective (freeBimod B V) :=
  let := ind_projective ℂ V
  freeBimod_projective B V

/-- The free bimodule on the underlying object presents any bimodule. -/
def ind_presentation (P : Bimod (Mon.mk B) (Mon.mk B)) : ProjectivePresentation P :=
  let := ind_projective ℂ P.X
  freeBimodPresentation B P (𝟙 P.X)

theorem ind_enoughProjectives : EnoughProjectives (Bimod (Mon.mk B) (Mon.mk B)) :=
  ⟨fun P => ⟨ind_presentation B P⟩⟩

attribute [local instance] bimodAbelian

/-- Arbitrary bimodules over the ind-algebra admit projective resolutions. -/
theorem ind_resolutions : HasProjectiveResolutions (Bimod (Mon.mk B) (Mon.mk B)) :=
  let := ind_enoughProjectives B
  inferInstance

open BraidCoinvariants.IndAlgebra

theorem coinvariant_free_projective (X : C) (V : Ind C) :
    Projective (freeBimod (total X) V) :=
  ind_free_projective (total X) V

theorem coinvariant_resolutions (X : C) :
    HasProjectiveResolutions (Bimod (Mon.mk (total X)) (Mon.mk (total X))) :=
  ind_resolutions (total X)

end CatLib.Frobenius.Hochschild
