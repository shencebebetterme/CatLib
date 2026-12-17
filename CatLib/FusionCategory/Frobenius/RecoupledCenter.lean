/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:41:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ModularPullback
public import CatLib.FusionCategory.GoodReduction.Existence
public import CatLib.FusionCategory.Center.SphericalModularity

/-! # The graded modular model of a spherical Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RecoupledCenter
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity FusionMultiplicity.Rules
attribute [local instance] Abelian.hasFiniteBiproducts FusionCategory.center centerRigid RigidForm.fusion RigidForm.rigid
  RecouplingPresentation.monoidal RecouplingPresentation.linear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    (P : RecouplingPresentation ℂ (Center C))
    (p : PivotalStructure C) (hp : p.IsSpherical)

@[instance_reducible] def braiding : BraidedCategory P.form.Space :=
  BraidedCategory.ofFullyFaithful P.equiv.functor

attribute [local instance] braiding

@[instance_reducible] def braided : P.equiv.functor.Braided where
  braided X Y := by
    simp +instances [braiding, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful]

attribute [local instance] braided

def ribbon : RibbonStructure P.form.Space :=
  (ribbonCenterOfSpherical ℂ p hp).pullback P.equiv.functor

theorem modular : (ribbon P p hp).IsModular ℂ := by
  let : P.equiv.functor.Additive := Functor.additive_of_preserves_binary_products _
  unfold ribbon
  apply modular_pullback
  exact isMugerNondegenerate_center ℂ

theorem dimension (X : Center C) :
    pivotalDimension ℂ (ribbon P p hp).toBraidingTwist.toPivotal (P.equiv.inverse.obj X) =
      pivotalDimension ℂ (centerPivotal p) X := by
  rw [ribbon, dimension_pullback]
  change quantumDimension ℂ (((centerPivotal p).iso.hom.app X ≫
    (drinfeldIso X).inv) ≫ (drinfeldIso X).hom) = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end CatLib.Frobenius.RecoupledCenter
