/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:43:47 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.CofreeAdjunction
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.QuantumDouble.GammaCoaction
public import CatLib.TensorCategory.DavydovYetter.Adjunction

/-! # The coregular central representation of GHS §4.3
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open Module QuantumDouble WithConv HopfAlgebra
open scoped RingTheory.LinearMap
local instance regularRigid : RigidCategory (FiniteModuleRep k H) :=
  rigidCategory (finite_antipode_bijective k H)
local notation "a" => Sigma.snd (cofreeAdjunction k H)
local notation "J" => 𝟙_ (RelativeCenter (forgetFinite k H))
local notation "D" => Module.Dual k H

/-- The cofree module on the field with its canonical half-braiding. -/
def coregular : Center (FiniteModuleRep k H) := RelativeCenter.rightObj (a) (J)

local notation "Q" => coregular k H

theorem coregular_action (b : H) (g : D) (h : H) :
    (show D from (Q).1.ρ b g) h = g (h * b) := rfl

/-- This is precisely the coefficient furnished by the lifted adjunction. -/
theorem coregular_restrict :
    (RelativeCenter.restrict (𝟭 (FiniteModuleRep k H))).obj (Q) = Bar.coregular (a) := rfl

/-- The counit determines the value of the relative crossing at one. -/
theorem coregular_counit (X : FiniteModuleRep k H) (g : D) (x : X.V) :
    finiteRational.contract X.V (Dual.eval k H 1)
      (((Q).2.β X).hom.hom.hom (g ⊗ₜ[k] x)) = g 1 • x := by
  have e := RelativeCenter.rightCrossing_counit (a) (J) X
  have d := congrArg (fun f : (U).obj (Q).1 ⊗ (U).obj X ⟶ (U).obj X ⊗ 𝟙_ _ =>
    f.hom.hom (g ⊗ₜ[k] x)) e
  change (Dual.eval k H 1).lTensor X.V (((Q).2.β X).hom.hom.hom (g ⊗ₜ[k] x)) =
    (TensorProduct.rid k X.V).symm (TensorProduct.lid k X.V (g 1 ⊗ₜ[k] x)) at d
  change TensorProduct.rid k X.V _ = _
  rw [d, LinearEquiv.apply_symm_apply]
  rfl

end CatLib.DavydovYetter.Hopf
