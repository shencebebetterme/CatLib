/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:27:39 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.LeftFormula
public import CatLib.TensorCategory.Center.EndHalfBraiding

/-! # The module category of a Hopf algebra in the center

The left actions in the base category use only the half-braiding.
We retain reversed tensor order for left modules as in LeftFormula.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]

open MonoidalOpposite
open scoped HopfObj

namespace Bosonization
variable (B : Center C) [HopfObj B]

abbrev carrier := B.1

scoped instance mon : MonObj (carrier B) where
  one := η[B].f
  mul := μ[B].f
  one_mul := congrArg Center.Hom.f (MonObj.one_mul B)
  mul_one := congrArg Center.Hom.f (MonObj.mul_one B)
  mul_assoc := congrArg Center.Hom.f (MonObj.mul_assoc B)

scoped instance comon : ComonObj (carrier B) where
  counit := ε[B].f
  comul := Δ[B].f
  counit_comul := (congrArg Center.Hom.f (ComonObj.counit_comul B)).trans (Center.leftUnitor_inv_f B)
  comul_counit := (congrArg Center.Hom.f (ComonObj.comul_counit B)).trans (Center.rightUnitor_inv_f B)
  comul_assoc := congrArg Center.Hom.f (ComonObj.comul_assoc B)

/-- The central Hopf algebra acting on the base from the left. -/
def data : Data (mop (carrier B)) where
  s X := (B.2.β X.unmop).mop
  natural f := Quiver.Hom.unmop_inj (B.2.naturality f.unmop)
  tensor X Y := Quiver.Hom.unmop_inj (B.2.monoidal Y.unmop X.unmop)
  unit := Quiver.Hom.unmop_inj (FusionCenter.halfBraiding_unit B)
  comul X := Quiver.Hom.unmop_inj (Δ[B].comm X.unmop)
  counit X := Quiver.Hom.unmop_inj (ε[B].comm X.unmop)
  one X := Quiver.Hom.unmop_inj (η[B].comm X.unmop)
  mul X := Quiver.Hom.unmop_inj (μ[B].comm X.unmop)
  one_counit := Quiver.Hom.unmop_inj (congrArg Center.Hom.f (BimonObj.one_counit B))
  one_comul := by
    apply Quiver.Hom.unmop_inj
    change η[B].f ≫ Δ[B].f = (ρ_ (𝟙_ C)).inv ≫ (η[B].f ⊗ₘ η[B].f)
    rw [show (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv by monoidal]
    have h := congrArg Center.Hom.f (Bimon.one_comul B)
    rw [Center.comp_f,Center.comp_f,Center.leftUnitor_inv_f] at h
    exact h
  mul_counit := by
    apply Quiver.Hom.unmop_inj
    change μ[B].f ≫ ε[B].f = (ε[B].f ⊗ₘ ε[B].f) ≫ (ρ_ (𝟙_ C)).hom
    rw [show (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom by monoidal]
    exact congrArg Center.Hom.f (Bimon.mul_counit B)
  mul_comul := by
    change _ = _ ≫ cross (mop (carrier B)) (Y := mop B.1) (H := mop B.1) (B.2.β B.1).hom.mop (mop (carrier B)) ≫ _
    rw [cross_rev]
    have h := congrArg Center.Hom.f (BimonObj.mul_comul B)
    simp only [tensorμ,Center.comp_f,Center.associator_inv_f,Center.whiskerLeft_f] at h
    exact Quiver.Hom.unmop_inj h
  S := 𝒮[B].f.mop
  left := Quiver.Hom.unmop_inj (congrArg Center.Hom.f (HopfObj.antipode_right B))
  right := Quiver.Hom.unmop_inj (congrArg Center.Hom.f (HopfObj.antipode_left B))

end Bosonization
end CatLib.CentralHopf
