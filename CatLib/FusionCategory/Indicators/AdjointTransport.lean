/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:34:31 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.AdjointObject
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Transport of the adjoint object under monoidal equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RigidCategory C] [RigidCategory D]

variable (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]
local notation "K" => mapEquivalence F

omit [RigidCategory C] [RigidCategory D] in
theorem center_eta : (η (K)).f = η F := by
  apply (cancel_epi (ε F)).mp
  rw [ε_η]
  have h := congrArg Center.Hom.f (ε_η (K))
  change (𝟙 _ ≫ ε F) ≫ (η (K)).f = 𝟙 _ at h
  rw [id_comp] at h
  exact h

theorem center_dual_inv (Z : Center C) :
    (dualComparison (K) Z).inv.f = (dualComparison F Z.1).inv := by
  have h := congrArg Center.Hom.f (comparison_cap (K) Z)
  change (dualComparison (K) Z).inv.f ▷ F.obj Z.1 ≫ ε_ (F.obj Z.1) ((F.obj Z.1)ᘁ) =
    (𝟙 _ ≫ μ F (Z.1ᘁ) Z.1) ≫ F.map (ε_ Z.1 (Z.1ᘁ)) ≫ (η (K)).f at h
  rw [id_comp,center_eta,← comparison_cap] at h
  apply (cancel_mono (λ_ _).inv).mp
  have eq := congrArg (tensorRightHomEquiv _ (F.obj Z.1) ((F.obj Z.1)ᘁ) (𝟙_ D)) h
  erw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation] at eq
  exact eq

theorem center_dual_hom (Z : Center C) :
    (dualComparison (K) Z).hom.f = (dualComparison F Z.1).hom := by
  apply (cancel_epi (dualComparison F Z.1).inv).mp
  erw [Iso.inv_hom_id, ← center_dual_inv, ← Center.comp_f,Iso.inv_hom_id]
  rfl

theorem center_double (Z : Center C) :
    (doubleComparison (K) Z).hom.f = (doubleComparison F Z.1).hom := by
  simp only [doubleComparison,Iso.trans_hom,Iso.symm_hom,Center.comp_f,dualIso,
    centerRightMate_underlying,center_dual_inv,center_dual_hom]
  rfl

theorem forgetLift (Z : PivotalPair (Center C)) :
    (image (Center.forget C) Z).lift.hom = Z.lift.hom.f := by
  change Z.lift.hom.f ≫ (doubleComparison (Center.forget C) Z.obj).hom = _
  rw [forget_double]
  exact comp_id _

set_option maxHeartbeats 700000 in
def forgetSquare : map (Center.forget C) ⋙ map F ≅ map (K) ⋙ map (Center.forget D) :=
  NatIso.ofComponents (fun Z => isoMk (Iso.refl (F.obj Z.obj.1)) (by
    change 𝟙 _ ≫ (image (Center.forget D) (image (K) Z)).lift.hom =
      (F.map (image (Center.forget C) Z).lift.hom ≫ (doubleComparison F Z.obj.1).hom) ≫
        (doubleDual D).map (𝟙 _)
    erw [forgetLift,forgetLift,id_comp,(doubleDual D).map_id,comp_id]
    change F.map Z.lift.hom.f ≫ (doubleComparison (K) Z.obj).hom.f = _
    rw [center_double])) (fun f => by
    apply Subtype.ext
    change F.map f.1.f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f.1.f
    simp)
/-- In a commutative square with vertical equivalences, the composites
of the horizontal functors with their right adjoints correspond. -/
def transportAdjoint {A B E H : Type*} [Category* A] [Category* B] [Category* E] [Category* H]
    {U : A ⥤ B} {I : B ⥤ A} {V : E ⥤ H} {J : H ⥤ E}
    (a : U ⊣ I) (b : V ⊣ J) {P : A ⥤ E} {Q : B ⥤ H} [P.IsEquivalence] [Q.IsEquivalence]
    (s : U ⋙ Q ≅ P ⋙ V) {X : B} {Y : H} (e : Q.obj X ≅ Y) :
    Q.obj (U.obj (I.obj X)) ≅ V.obj (J.obj Y) := by
  let t := ((a.comp Q.asEquivalence.toAdjunction).ofNatIsoLeft s).rightAdjointUniq
    (P.asEquivalence.toAdjunction.comp b)
  let i : X ≅ Q.inv.obj Y := Q.asEquivalence.unitIso.app X ≪≫ Q.inv.mapIso e
  let j : I.obj X ≅ P.inv.obj (J.obj Y) := I.mapIso i ≪≫ t.app Y
  exact s.app (I.obj X) ≪≫ V.mapIso (P.mapIso j ≪≫ P.asEquivalence.counitIso.app (J.obj Y))

variable {I : C ⥤ Center C} {J : D ⥤ Center D} (a : Center.forget C ⊣ I) (b : Center.forget D ⊣ J)

/-- The adjoint object is transported as a pivotal pair. -/
def adjointIso : image F (adjoint a) ≅ adjoint b :=
  transportAdjoint (liftRight a).2 (liftRight b).2 (forgetSquare F) (εIso (map F)).symm

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem indicator_iso {V W : PivotalPair C} (e : V ≅ W) (n r : ℤ) :
    indicator k V n r = indicator k W n r := by
  let i : dual V ≅ dual W := (dualIso e).symm
  match n,r with
  | .ofNat (m+1), r => exact positive_iso k e m r
  | .negSucc m, r => exact positive_iso k i m (-r)
  | .ofNat 0, .ofNat r => simp only [indicator,empty,closure_iso i]
  | .ofNat 0, .negSucc r => simp only [indicator,empty,closure_iso e]

/-- In the pivotal case of Theorem 6.7, one full turn of all strands
acts as the identity. No semisimplicity assumption enters the period. -/
theorem adjoint_period (p : PivotalStructure C) (m : ℕ) :
    (step k (adjoint a) m).toLinearMap ^ (m+1) = 1 := by
  rw [adjoint_pivotal a p, step_pivotal]
  exact cyclicRotationLinear_pow k p (Iso.ext (pivotal_unit_component p)) _ _

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [F.Additive] [F.Linear k]

include F in
/-- Shimizu, Theorem 6.2. The two central right adjoints can be chosen independently. -/
theorem adjoint_indicator (n r : ℤ) :
    indicator k (adjoint a) n r = indicator k (adjoint b) n r :=
  (indicator_map k F (adjoint a) n r).trans (indicator_iso k (adjointIso F a b) n r)

end CatLib.FusionCenter.PivotalPair
