/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:46:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactCenter
public import CatLib.TensorCategory.Module.ExactModuleConverse

/-! # The braided center of a module dual (EGNO 8.5.3)

For a finite tensor category, a single nonzero object of the module
category detects nonzero acting objects. The faithful-action center
equivalence thus gives the proposition even without indecomposability
or projective exactness. Nonzeroness matters since the zero module
category also satisfies the no-direct-sum definition of indecomposability.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [FiniteTensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

local notation "D" => DualModuleCategory C M k
local instance dualCenterBraidingPreservesColimits (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance dualCenterBraidingActionAdditive (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _

/-- A nonzero linear module category over a finite tensor category is faithful. -/
theorem faithful_of_nonzero (nz : ∃ m : M, ¬ IsZero m) : IsFaithfulModuleCategory C M := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  obtain ⟨m, hm⟩ := nz
  intro X _ _
  exact ⟨m, fun h => Simple.not_isZero X (actionRight_detects_zero (C := C) m hm X h)⟩

/-- The center of the module dual is braided equivalent to the center
of the acting category equipped with its reverse braiding. -/
def braidedCenterOfNonzero (nz : ∃ m : M, ¬ IsZero m) :
    letI := reverseBraiding (Center C)
    LinearBraidedEquivalence k (Center D) (Center C) := by
  let e := centerEquivalenceOfFaithful k (faithful_of_nonzero k (C := C) nz)
  letI := reverseBraiding (Center D)
  let s := e.symm
  exact s.reverse

end CatLib.DualModuleCategory
