/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:44:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.DoubleDualExact
public import CatLib.FusionCategory.Center.Morita
public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear

/-! # Centers of faithful module categories

The double centralizer theorem identifies central translations with the
endofunctors commuting with both actions on the module category. Comparing
the resulting centers reverses the braiding under our composition convention.
Neither projective exactness nor semisimplicity is needed for this argument.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction

namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace RelativeCenter

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [Preadditive C] [MonoidalPreadditive C]
    [Preadditive D] [MonoidalPreadditive D]

instance push_additive [F.Additive] : (push F).Additive where
  map_add {_ _ f g} := Hom.ext (F.map_add (f := f.f) (g := g.f))

instance push_linear (k : Type*) [Semiring k] [Linear k C] [Linear k D]
    [MonoidalLinear k C] [MonoidalLinear k D] [F.Linear k] : (push F).Linear k where
  map_smul {_ _} f r := Hom.ext (F.map_smul r f.f)

end RelativeCenter

namespace DualModuleCategory
variable (k : Type*) [Field k] {C M : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

local notation "D" => DualModuleCategory C M k
local notation "K" => doubleDualAction k C M

local instance exactCenter_left (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance exactCenter_right (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- EGNO 7.16.1 in commuting-actions form. A central object acts on the
module category by translation, as an endofunctor equivariant for both
the original action and evaluation by its dual. -/
theorem simultaneousActionIsEquivalence (hf : IsFaithfulModuleCategory C M) :
    (RelativeCenter.push K).IsEquivalence := by
  let := doubleDualIsEquivalenceOfFaithful k hf
  infer_instance

instance dualCenterComparison_monoidal : (dualCenterComparison k C M).Monoidal := by
  unfold dualCenterComparison
  infer_instance

/-- The other comparison in EGNO 7.16.2 identifies the center of the
dual with the same category of simultaneous endofunctors. -/
theorem dualCenterComparisonIsEquivalence (hf : IsFaithfulModuleCategory C M) :
    (dualCenterComparison k C M).IsEquivalence := by
  let := simultaneousActionIsEquivalence k hf
  let J := centerAction C M k
  let S := dualCenterComparison k C M
  let : (J ⋙ S).IsEquivalence := Functor.isEquivalence_of_iso (doubleCenterComparisonIso k C M).symm
  let := doubleDualIsEquivalenceOfFaithful k hf
  let : J.IsEquivalence := centerActionIsEquivalenceOfDoubleDual k C M
  exact Functor.isEquivalence_of_comp_left J S

/-- EGNO 7.16.2. The central action is a tensor equivalence for a
faithful linear action of any finite multitensor category. -/
theorem centerActionIsEquivalenceOfFaithful (hf : IsFaithfulModuleCategory C M) :
    (centerAction C M k).IsEquivalence := by
  let := doubleDualIsEquivalenceOfFaithful k hf
  exact centerActionIsEquivalenceOfDoubleDual k C M

/-- The canonical equivalence (7.50), including its linearity and the
braiding reversal from composition in the module dual. -/
def centerEquivalenceOfFaithful (hf : IsFaithfulModuleCategory C M) :
    letI := reverseBraiding (Center D)
    LinearBraidedEquivalence k (Center C) (Center D) := by
  let := doubleDualIsEquivalenceOfFaithful k hf
  exact centerEquivalence k C M

end DualModuleCategory
end CatLib
