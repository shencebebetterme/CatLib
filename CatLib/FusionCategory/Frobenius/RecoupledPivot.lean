/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:02:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GradedTwist
public import CatLib.FusionCategory.Frobenius.MarkedPlaces
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # The pivotal isomorphism on every recoupled central object is integral -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RecoupledCenter
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open FusionTree BraidCoordinates Contraction DeligneTensorProduct NumberField
open scoped NNReal Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
  RigidForm.fusion RigidForm.rigid line_simple RecouplingPresentation.monoidal
  RecouplingPresentation.linear braiding braided fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : RecouplingPresentation ℂ (Center C)) (p : PivotalStructure C) (hp : p.IsSpherical)
    (q : BraidCoordinates.Pairings P.form) {cup cap : P.I → ℂˣ}


variable {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree P.I × FusionTree P.I → ℕ} {l : Lattice ℂ P.form.line d}
    (hr : BraidCoordinates.Pairings.Realizes P.form q cup cap)
    (hw : IsNonarchimedean w)
    (h : WordLattice (ribbon P p hp).toBraidingTwist.toPivotal (factor P p hp)
        (moves P.form cup cap) w l)

open SumFrame
include hr hw in
omit [Fintype (SimpleClass C)] in
theorem pivot {X : Center C} (x : SumFrame P.form.line (P.equiv.inverse.obj X)) :
    letI := P.equiv.inverseMonoidal
    let t := Partner.extend (BraidCoordinates.Pairings.partner P.form q)
    Small P.equiv.inverse x (dualImage P.equiv.inverse t (Xᘁ : Center C)
      (dualImage P.equiv.inverse t X x)) h ((centerPivotal p).iso.app X).hom := by
  let : P.equiv.functor.Braided := RecoupledCenter.braided P
  let := P.equiv.inverseMonoidal
  let : P.equiv.inverse.Braided := inverseBraided P.equiv
  let t := Partner.extend (BraidCoordinates.Pairings.partner P.form q)
  let r := ribbonCenterOfSpherical ℂ p hp
  have ht : Small P.equiv.inverse x x h (r.θ.hom.app X) := by
    rw [SumFrame.Small,twist_inverse (k := ℂ) (C := P.form.Space) (D := Center C) P.equiv r X]
    exact BraidCoordinates.twist P.form h (ribbon P p hp) x
  have hd := mapped_drinfeld P.equiv.inverse x (unitLine P.form) h hw
    (associators P.form h) (unitors P.form h) (crossings P.form h) t (dualBounds P.form h q hr)
  have eq : ((centerPivotal p).iso.app X).hom = r.θ.hom.app X ≫ (drinfeldIso X).hom := by
    change _ = ((centerPivotal p).iso.hom.app X ≫ (drinfeldIso X).inv) ≫ (drinfeldIso X).hom
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  rw [eq]
  exact mapped_comp P.equiv.inverse _ _ _ h hw ht hd

end CatLib.Frobenius.RecoupledCenter
