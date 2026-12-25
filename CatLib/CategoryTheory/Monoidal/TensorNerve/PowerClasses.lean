/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:19:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Third
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Identity
public import CatLib.CategoryTheory.Monoidal.TensorNerve.CoordinateChange
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Twisting classes on the usual tensor powers
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
open CatLib.Cosimplicial
variable (F : C ⥤ D) [base : F.Monoidal]

/-- Monoidal structures on a fixed functor, up to monoidal natural isomorphism. -/
def powerStructures : Quotient (unitalSetoid F) ≃
    Cohomology (group_one_commutative F) (le_refl 1) :=
  (structuresEquiv F).trans ((groupCoordinates F).classes _ _ _ _)

/-- The class of a particular tensorator relative to the original one. -/
theorem powerStructures_apply (m : F.Monoidal) :
    letI : F.Monoidal := base
    powerStructures F (Quotient.mk _ m) =
      Cosimplicial.classOf (group_one_commutative F) (le_refl 1)
        ⟨autPower F 2 (twoAut F (monoidalEquiv base m).val),
          ((groupCoordinates F).cycle_iff _).mpr ((cycle_two F _).mpr
            (monoidalEquiv base m).property)⟩ := rfl

variable (C)

/-- Associators on a fixed tensor product up to equivalence on the identity. -/
def powerForms : Forms (ofMonoidal C) ≃
    Cohomology (group_two_commutative C) (le_refl 2) :=
  (formsEquiv C).trans ((groupCoordinates (𝟭 C)).classes _ _ _ _)

/-- The cohomology group computed using the ordinary tensor square. -/
def powerKernel : CohomologyGroup (group_two_commutative C) (m := 1) (le_refl 2) ≃*
    (TensorAut.forget (ofMonoidal C)).ker :=
  ((groupCoordinates (𝟭 C)).quotient (aut_commutative_id C) (group_two_commutative C)
    (m := 1) (le_refl 2) (le_refl 2)).symm.trans (kernelEquiv C)

end Low

end CatLib.TensorNerve
