/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:33:22 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.AdjointAction

/-! # A degree-one period without a tensor comparison -/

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

open CentralEnd
variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (P : Presentation C)

/-- The degree-one space, with the trailing unit of a tensor word removed. -/
def oneEquiv : (𝟙_ C ⟶ tensorPowerObject (adjoint a).obj 1) ≃ (𝟭 C ⟶ 𝟭 C) :=
  (Iso.homCongr (Iso.refl (𝟙_ C)) (ρ_ (adjoint a).obj)).trans (actionEquiv a P)

theorem oneEquiv_app (f : 𝟙_ C ⟶ tensorPowerObject (adjoint a).obj 1) (T : C) :
    (oneEquiv a P f).app T = evaluateStrand (adjoint a) (I.obj (𝟙_ C)).2 (adjointCounit a)
      (f ≫ (ρ_ (adjoint a).obj).hom) T := by
  change (actionEquiv a P (𝟙 _ ≫ f ≫ (ρ_ _).hom)).app T = _
  rw [id_comp,actionEquiv_apply]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem step_single (V : PivotalPair C) (f : 𝟙_ C ⟶ tensorPowerObject V.obj 1) :
    step k V 0 f ≫ (ρ_ V.obj).hom =
      doubleDualUnit.hom ≫ (doubleDual C).map (f ≫ (ρ_ V.obj).hom) ≫ V.lift.inv := by
  have h := rotate_end k V (f ≫ (ρ_ V.obj).hom)
  erw [assoc f (ρ_ V.obj).hom,Iso.hom_inv_id,comp_id] at h
  rw [step_apply]
  change (rotate k V _ f ≫ (λ_ V.obj).hom ≫ (ρ_ V.obj).inv) ≫ _ = _
  rw [assoc,assoc,Iso.inv_hom_id,comp_id]
  exact h

/-- The rotation corresponds to transport of natural endomorphisms through
the double dual. This is the one-variable instance of Equation (6.12). -/
theorem oneEquiv_step (f : 𝟙_ C ⟶ tensorPowerObject (adjoint a).obj 1) (T : C) :
    (oneEquiv a P (step k (adjoint a) 0 f)).app ((doubleDual C).obj T) =
      (doubleDual C).map ((oneEquiv a P f).app T) := by
  rw [oneEquiv_app,oneEquiv_app,step_single]
  exact evaluate_turn _ _ (image_crosses (coinduce a (𝟙_ (PivotalPair C)))) _ _ _

theorem oneEquiv_pow (f : 𝟙_ C ⟶ tensorPowerObject (adjoint a).obj 1) (T : C) (r : ℕ) :
    (oneEquiv a P (((step k (adjoint a) 0).toLinearMap ^ r) f)).app
      ((power (doubleDual C) r).obj T) =
      (power (doubleDual C) r).map ((oneEquiv a P f).app T) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply]
    erw [oneEquiv_step a P k _ ((power (doubleDual C) r).obj T),ih]
    rfl

include P in
/-- Shimizu, Theorem 6.8 on the adjoint object. No tensor compatibility
is required of the isomorphism in degree one. -/
theorem adjoint_single {r : ℕ} (i : 𝟭 C ≅ power (doubleDual C) r) :
    (step k (adjoint a) 0).toLinearMap ^ r = 1 := by
  ext f
  apply (oneEquiv a P).injective
  ext T
  rw [Module.End.one_apply]
  apply (cancel_mono (i.hom.app T)).mp
  let t := oneEquiv a P (((step k (adjoint a) 0).toLinearMap ^ r) f)
  erw [← t.naturality (i.hom.app T),oneEquiv_pow,← i.hom.naturality]
  rfl

theorem finite_single (K : Type*) [Field K] {B : Type*} [Category* B]
    [FiniteMultitensorCategory K B] {J : B ⥤ Center B} (b : Center.forget B ⊣ J)
    {r : ℕ} (i : 𝟭 B ≅ power (doubleDual B) r) :
    (step K (adjoint b) 0).toLinearMap ^ r = 1 := by
  choose E ev bij using fun X : B => CentralEnd.exists_end K X
  exact adjoint_single b (ofBijective E ev bij) K i

end CatLib.FusionCenter.PivotalPair
