/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:47:21 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.TensorEvaluation
public import CatLib.FusionCategory.Indicators.FinitePeriod

/-! # Rotation on endomorphisms of tensor products -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
open Radford
attribute [local instance] centerRigid
open CentralEnd CentralEnd.Strands TransportSquare
variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (P : Presentation C)
local notation "B" => I.obj (𝟙_ C)
local notation "A" => adjoint a
local notation "D" => doubleDual C
attribute [local instance] rightMonoidal
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem tensor_turn {m : ℕ} (w : Tuple C m) (f : 𝟙_ C ⟶ tensorPowerObject (A).obj (m+1)) :
    (tensorEquiv a P k m (((step k (A) m).toLinearMap ^ (m+1)) f)).app (dualTuple w) ≫
        (tupleIso w).hom =
      (tupleIso w).hom ≫ (D).map ((tensorEquiv a P k m f).app w) := by
  have e : Commutes (εIso (D)) (wordLift (A) (m+1)) f
      (((step k (A) m).toLinearMap ^ (m+1)) f) := by
    unfold Commutes
    rw [full_turn,rightUnitIso,assoc,assoc,Iso.inv_hom_id,comp_id]
  rw [tensorEquiv_app,tensorEquiv_app]
  exact (leftUnit (tupleIso w)).inverse.comp ((e.right (tupleIso w)).comp (action_square a P w))

/-- Rotation in the endomorphism presentation via the right adjoint
identification (6.9). -/
def tensorRotation (m : ℕ) :
    (Strands.product C m ⟶ Strands.product C m) ≃ₗ[k] (Strands.product C m ⟶ Strands.product C m) :=
  (tensorEquiv a P k m).symm.trans ((step k (A) m).trans (tensorEquiv a P k m))

theorem tensorRotation_pow (m r : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject (A).obj (m+1)) :
    ((tensorRotation a P k m).toLinearMap ^ r) (tensorEquiv a P k m f) =
      tensorEquiv a P k m (((step k (A) m).toLinearMap ^ r) f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
    simp only [tensorRotation,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
    rfl

/-- Proposition 6.6 in the right adjoint presentation. The tuple
comparison is explicit, so strict preservation of products is unnecessary. -/
theorem tensorRotation_full {m : ℕ} (w : Tuple C m) (t : Strands.product C m ⟶ Strands.product C m) :
    (((tensorRotation a P k m).toLinearMap ^ (m+1)) t).app (dualTuple w) ≫ (tupleIso w).hom =
      (tupleIso w).hom ≫ (D).map (t.app w) := by
  obtain ⟨f,rfl⟩ := (tensorEquiv a P k m).surjective t
  rw [tensorRotation_pow]
  exact tensor_turn a P k w f

theorem tensorRotation_period {r : ℕ} (p : Return C r) (m : ℕ) :
    orderOf (tensorRotation a P k m) ∣ (m+1)*r := by
  apply orderOf_dvd_of_pow_eq_one
  apply LinearEquiv.ext
  intro t
  obtain ⟨f,rfl⟩ := (tensorEquiv a P k m).surjective t
  have e := tensorRotation_pow a P k m ((m+1)*r) f
  rw [adjoint_power a k p,Module.End.one_apply,← linear_pow] at e
  exact e


/-- Compute every integer winding on endomorphisms of the tensor product. -/
theorem tensorRotation_trace (m : ℕ) (j : ℤ) :
    LinearMap.trace k _ (tensorRotation a P k m ^ j).toLinearMap = positive k (A) m j := by
  symm
  apply trace_winding (tensorEquiv a P k m) (step k (A) m) (tensorRotation a P k m)
  intro f
  exact DFunLike.congr_arg (tensorEquiv a P k m)
    (DFunLike.congr_arg (step k (A) m) ((tensorEquiv a P k m).symm_apply_apply f))

/-- Choose the representing ends in a finite category. -/
def finitePresentation (K : Type*) [Field K] (E : Type*) [Category* E]
    [FiniteMultitensorCategory K E] : Presentation E := by
  choose V ev bij using fun X : E => CentralEnd.exists_end K X
  exact ofBijective V ev bij

theorem finite_tensor_order (K : Type*) [Field K] [IsAlgClosed K]
    (E : Type*) [Category* E] [FiniteTensorCategory K E] (m : ℕ) :
    orderOf (tensorRotation (finiteAdjunction K E).2 (finitePresentation K E) K m) ∣
      (m+1)*doubleDualOrder K E :=
  tensorRotation_period _ _ K (leastReturn K E) m

end CatLib.FusionCenter.PivotalPair
