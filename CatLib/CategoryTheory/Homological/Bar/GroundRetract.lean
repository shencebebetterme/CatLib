/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:00:01 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ScalarProjective

/-! # When relative projectives are ordinary projectives

Suppose the ground ring is a module summand of a projective algebra
via the unit. Then the two notions agree on every module exactly
when every module over the ground ring is projective.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
local notation "U" => ground k R

variable (s : R →ₗ[k] k) (hs : s 1 = 1)
include hs

/-- Split the unit on arbitrary modules using the given linear retraction. -/
def groundRetract (X : ModuleCat.{u} k) : Retract X ((U).obj ((induce k R).obj X)) where
  i := (adjunction k R).unit.app X
  r := ModuleCat.ofHom ((TensorProduct.lid k X).toLinearMap.comp
    ((s.rTensor X).comp (underlying k R X).symm.toLinearMap))
  retract := by
    ext x
    change (TensorProduct.lid k X) ((s.rTensor X) (1 ⊗ₜ[k] x)) = x
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hs, one_smul]

variable [Module.Projective k R]

theorem induced_iff (X : ModuleCat.{u} k) :
    Projective ((induce k R).obj X) ↔ Projective X := by
  constructor
  · intro h
    let := ((projective_iff k R _).mp h).2
    exact (groundRetract k R s hs X).projective
  · intro h
    exact induced_projective k R X

theorem all_projectives_iff :
    (∀ X : ModuleCat.{u} R, IsSplitEpi ((adjunction k R).counit.app X) ↔ Projective X) ↔
      ∀ X : ModuleCat.{u} k, Projective X := by
  constructor
  · intro h X
    apply (induced_iff k R s hs X).mp
    exact (h _).mp ((IsProjectiveRelativeTo.iff_split_counit (adjunction k R)).mp
      (Bar.projective_free (adjunction k R) X))
  · intro h X
    rw [projective_iff k R, and_iff_left (h _)]

end CatLib.ScalarExtension
