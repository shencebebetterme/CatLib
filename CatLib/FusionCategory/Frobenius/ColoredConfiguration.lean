/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:31:37 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.IntermediateGroup
public import CatLib.FusionCategory.Frobenius.ColoredBraid

/-! # The configuration space in §4

An ordered configuration remembers labels. The colored configuration
forgets their order within each color. A loop therefore acts on the
same tensor word on which the color stabilizer acts.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open ArtinBraid PlaneConfiguration Equiv MulOpposite

variable {I : Type*} {n : ℕ} (w : Fin n → I)

/-- The Young subgroup of the given coloring. -/
def colorPerm : Subgroup (Perm (Fin n)) where
  carrier := {p | w ∘ p = w}
  one_mem' := rfl
  mul_mem' {a b} ha hb := (congrArg (· ∘ b) (show w ∘ a = w from ha)).trans hb
  inv_mem' {a} ha := by
    simpa [Function.comp_def] using (congrArg (· ∘ (a⁻¹ : Perm _))
      (show w ∘ a = w from ha)).symm

/-- The configuration of distinct points of the plane unordered within colors. -/
abbrev Configuration := Intermediate (colorPerm w)

abbrev basePoint : Configuration w := Intermediate.point (colorPerm w)

abbrev configurationGroup := FundamentalGroup (Configuration w) (basePoint w)

/-- With path multiplication from left to right a positive half turn
of two neighboring points of the same color gives the positive generator. -/
def configurationBraids : (configurationGroup w)ᵐᵒᵖ ≃* stabilizer w :=
  Intermediate.artin (colorPerm w)

/-- For Mathlib's fundamental group, composition traverses the right path first. -/
def monodromyBraids : configurationGroup w ≃* stabilizer w :=
  (MulEquiv.inv' _).trans (configurationBraids w)

theorem forget_configuration (a : (configurationGroup w)ᵐᵒᵖ) :
    artinLoops n (configurationBraids w a).val = Intermediate.forgetLoop (colorPerm w) a :=
  Intermediate.artin_forget _ _

theorem configuration_classifies :
    IsEilenbergMacLaneOne (stabilizer w) (Configuration w) :=
  Intermediate.classifies (colorPerm w)

end CatLib.Frobenius.ColoredBraid
