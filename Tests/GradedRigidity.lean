/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:56:12 +08:00
-/
import CatLib.TensorCategory.Extension.AutomaticRigidity
import Mathlib.CategoryTheory.Monoidal.Discrete

/-! # Recovering duals in a discrete group

The only neutral object is the unit. Right translation by `g` has inverse
translation by `g⁻¹`, which supplies the two ordinary adjunctions.
-/

noncomputable section
namespace Test.GradedRigidity
open CatLib CategoryTheory MonoidalCategory

variable {G : Type*} [Group G]

private def translation (g : G) :
    tensorRight (Discrete.mk g) ⊣ tensorRight (Discrete.mk g⁻¹) where
  unit := { app X := Discrete.eqToHom (mul_inv_cancel_right X.as g).symm }
  counit := { app X := Discrete.eqToHom (inv_mul_cancel_right X.as g) }

@[instance_reducible] private def rigid (G : Type*) [Group G] : RigidCategory (Discrete G) :=
  gradedRigidCategory Discrete.as (fun _ _ => rfl)
    (fun X h => by
      rw [show X = 𝟙_ (Discrete G) from Discrete.ext h]
      infer_instance)
    (fun X h => by
      rw [show X = 𝟙_ (Discrete G) from Discrete.ext h]
      infer_instance)
    (fun g => ⟨⟨g⁻¹⟩, ⟨g⟩, rfl, rfl, ⟨Retract.ofIso (Discrete.eqToIso (inv_mul_cancel g).symm)⟩⟩)
    (fun X => (translation X.as).isLeftAdjoint)
    (fun X => by
      have h := (translation X.as⁻¹).isRightAdjoint
      rw [inv_inv] at h
      exact h)

attribute [local instance] rigid

example (X : Discrete G) : (Xᘁ).as = X.as⁻¹ :=
  eq_inv_of_mul_eq_one_left (Discrete.eq_of_hom (ε_ X (Xᘁ)))

example (X : Discrete G) : (ᘁX).as = X.as⁻¹ :=
  eq_inv_of_mul_eq_one_right (Discrete.eq_of_hom (ε_ (ᘁX) X))

#print axioms CatLib.GradedLineator.lax
#print axioms CatLib.GradedLineator.oplax
#print axioms CatLib.ModuleFunctor.exactPairingAtUnit
#print axioms CatLib.gradedRigidCategory

end Test.GradedRigidity
