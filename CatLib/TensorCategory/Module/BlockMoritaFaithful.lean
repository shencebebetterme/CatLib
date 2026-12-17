/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:09:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaIdeals
public import CatLib.TensorCategory.Module.BlockMoritaIndecomposable

/-!
# Faithfulness over an indecomposable multitensor category

The annihilator of a module category is a two-sided Serre tensor ideal.
Over an indecomposable finite multitensor category, a nonzero module
category therefore has zero annihilator. This is the observation after
EGNO 7.12.9, applied to the columns of Proposition 7.17.5.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped CatLib.SerreSubcategory MonoidalLeftAction ZeroObject
set_option backward.isDefEq.respectTransparency false

section Annihilator
variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M]
    [Abelian M] [MonoidalLeftAction C M]

/-- The objects of the acting category whose action is identically zero. -/
def actionAnnihilator : ObjectProperty C := fun X => ∀ m : M, IsZero (X ⊙ₗ m)

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [Linear k M]
    [LinearModuleCategory C M k]

include k in
/-- Exactness in the acting variable gives the Serre condition. Both
tensor ideal conditions follow from the action associator. -/
theorem actionAnnihilator_isSerreTensorIdeal :
    IsSerreTensorIdeal (actionAnnihilator C M) where
  exists_zero := ⟨0, isZero_zero C, fun m => (actionRight C m).map_isZero (isZero_zero C)⟩
  prop_of_mono f _ h m := IsZero.of_mono ((actionRight C m).map f) (h m)
  prop_of_epi f _ h m := IsZero.of_epi ((actionRight C m).map f) (h m)
  prop_X₂_of_shortExact ex h₁ h₃ m :=
    (ObjectProperty.inverseImage (IsZero (C := M)) (actionRight C m)).prop_X₂_of_shortExact
      ex (h₁ m) (h₃ m)
  tensor_left A X h m := ((actionLeft M A).map_isZero (h m)).of_iso (αₗ A X m)
  tensor_right X A h m := (h (A ⊙ₗ m)).of_iso (αₗ X A m)

end Annihilator

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]

/-- EGNO 7.12.9. Every nonzero linear module category over an indecomposable
finite multitensor category is faithful. Projectivity of the action is not
needed for this direction. -/
theorem IsIndecomposableMultitensorCategory.faithful
    (hc : IsIndecomposableMultitensorCategory C) {M : Type*} [Category* M] [Abelian M]
    [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (m : M) (nz : ¬ IsZero m) : IsFaithfulModuleCategory C M := by
  have ann := (actionAnnihilator_isSerreTensorIdeal C M k).zero_or_all k hc
  have zero := ann.resolve_right fun all => nz ((all (𝟙_ C) m).of_iso (λₗ[C] m).symm)
  intro X _ _
  by_contra! triv
  exact Simple.not_isZero X (zero X triv)

/-- In the corrected hypotheses of EGNO 7.17.5 each column gives a faithful
module category. The simple summand of the unit witnesses nonvanishing. -/
theorem BlockMorita.column_faithful {U : C} [Simple U] (u : Retract U (𝟙_ C))
    (hc : IsIndecomposableMultitensorCategory C) : IsFaithfulModuleCategory C (Column u) := by
  let := columnLinear k u
  exact hc.faithful k (columnUnit k u) fun z => Simple.not_isZero U ((column u).ι.map_isZero z)

end CatLib
