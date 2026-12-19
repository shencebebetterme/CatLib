/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:29:34 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.PowerCrossing

/-! # Rotation periods of the adjoint object -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
open Radford
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

theorem image_crosses (Z : PivotalPair (Center C)) :
    Crosses (image (Center.forget C) Z) Z.obj.2 := by
  intro T
  rw [forgetLift,halfBraiding_doubleDual_tensor,← assoc]
  have e := Z.lift.hom.comm ((doubleDual C).obj T)
  exact congrArg (· ≫ (doubleDualTensor T Z.obj.1).hom) e |>.trans (assoc _ _ _)

variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I) {r : ℕ}

/-- The adjoint lift agrees with every monoidal return. The discrepancy
is central and fixes the counit, so adjunction forces it to be the identity. -/
theorem adjoint_lift (p : Return C r) :
    (iterLift (adjoint a) r).hom = p.iso.hom.app (adjoint a).obj := by
  let Z := coinduce a (𝟙_ (PivotalPair C))
  let A := adjoint a
  let g : A ⟶ 𝟙_ (PivotalPair C) := (coinduceEquiv a Z (𝟙_ (PivotalPair C))).symm (𝟙 Z)
  let s : Z.obj ⟶ Z.obj :=
    ⟨(iterLift A r).hom ≫ p.iso.inv.app A.obj,
      Crosses.comm _ _ (image_crosses Z) p⟩
  have e : s.f ≫ g.1 = g.1 := by
    have h : p.iso.inv.app A.obj ≫ g.1 =
        (power (doubleDual C) r).map g.1 ≫ p.iso.inv.app (𝟙_ C) :=
      (p.iso.inv.naturality g.1).symm
    change ((iterLift A r).hom ≫ p.iso.inv.app A.obj) ≫ g.1 = _
    rw [assoc,h,← assoc,← iterLift_natural,← p.unit,assoc,Iso.hom_inv_id_app]
    exact comp_id _
  have hs : s = 𝟙 Z.obj := by
    apply (a.homEquiv Z.obj (𝟙_ C)).symm.injective
    have t := a.homEquiv_naturality_left_symm s (𝟙 Z.obj)
    rw [comp_id] at t
    exact t.trans e
  apply (cancel_mono (p.iso.inv.app A.obj)).mp
  erw [Iso.hom_inv_id_app]
  exact congrArg Center.Hom.f hs

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Shimizu, Theorem 6.7, for the rotation on invariants of the adjoint
object. Any monoidal period of the double dual suffices. -/
theorem adjoint_power (p : Return C r) (m : ℕ) :
    (step k (adjoint a) m).toLinearMap ^ ((m+1)*r) = 1 :=
  step_period k p _ (adjoint_lift a p) m

end CatLib.FusionCenter.PivotalPair
