/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:18:20 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.FreeRotation
public import CatLib.TensorCategory.Pivotal.Cover.AdjointDuals
public import CatLib.FusionCategory.Indicators.FinitePeriod

/-! # Periods and traces through the free central object -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Centralizer
open FusionCenter FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] rightMonoidal
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
local notation "D" => doubleDual C
attribute [local instance] centerRigid
variable (Q : Centralizer (𝟭 C))
set_option quotPrecheck false
open Radford
local notation "F" => Q.freePair
set_option backward.isDefEq.respectTransparency false

variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

/-- The adjoint pivotal object is dual to the free one. -/
def freeDual : dual (F) ≅ adjoint a := imageUnitDual Q.adjunction a

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

def invariants (m : ℕ) :
    (𝟙_ C ⟶ tensorPowerObject (dual (F)).obj (m+1)) ≃ₗ[k] (product C m ⟶ product C m) :=
  (functional (F) k (m+1)).trans (Q.phi k m)

theorem rotation_invariants (m r : ℕ)
    (f : 𝟙_ C ⟶ tensorPowerObject (dual (F)).obj (m+1)) :
    ((Q.rotation k m).toLinearMap ^ r) (Q.invariants k m f) =
      Q.invariants k m (((step k (dual (F)) m).toLinearMap ^ r) f) := by
  simp only [invariants,LinearEquiv.trans_apply]
  erw [rotation_pow,barStep_pow]
  rfl

include a in
theorem rotation_trace (m : ℕ) (j : ℤ) :
    LinearMap.trace k _ (Q.rotation k m ^ j).toLinearMap = positive k (adjoint a) m j := by
  rw [← positive_iso k (Q.freeDual a)]
  symm
  apply trace_winding (Q.invariants k m) (step k (dual (F)) m) (Q.rotation k m)
  intro f
  simpa only [pow_one] using! Q.rotation_invariants k m 1 f

include a in
theorem rotation_period {r : ℕ} (p : Return C r) (m : ℕ) :
    orderOf (Q.rotation k m) ∣ (m+1)*r := by
  let e := Q.freeDual a
  have h : (iterLift (dual (F)) r).hom = p.iso.hom.app (dual (F)).obj := by
    apply (cancel_epi ((forget C).mapIso e.symm).hom).mp
    change e.inv.1 ≫ _ = e.inv.1 ≫ _
    rw [iterLift_natural,adjoint_lift a p]
    exact (p.iso.hom.naturality e.inv.1).symm
  apply orderOf_dvd_of_pow_eq_one
  apply LinearEquiv.ext
  intro t
  obtain ⟨f,rfl⟩ := (Q.invariants k m).surjective t
  have g := Q.rotation_invariants k m ((m+1)*r) f
  rw [step_period k p _ h,Module.End.one_apply,← linear_pow] at g
  exact g

/-- Shimizu, Theorem 6.7 for the operator defined through (6.10). -/
theorem finite_order (K : Type*) [Field K] [IsAlgClosed K]
    (E : Type*) [Category* E] [FiniteTensorCategory K E] (m : ℕ) :
    orderOf ((finite K E).rotation K m) ∣ (m+1)*doubleDualOrder K E :=
  rotation_period _ (CentralEnd.finiteAdjunction K E).2 K (leastReturn K E) m

end CatLib.HopfDouble.Centralizer
