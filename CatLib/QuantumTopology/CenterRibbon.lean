/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:10:57 +08:00
-/
module

public import CatLib.QuantumTopology.GaussSums
public import CatLib.QuantumTopology.Pivotal
public import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.DrinfeldCenter.Proofs
import Canon.TensorCat.DrinfeldCenterModular.Proofs

/-! # Spherical centers, their canonical ribbon, and both Gauss sums (R505 and R562)

The underlying Drinfeld map uses only the original duals, evaluation,
coevaluation and half-braiding of the central object. The center's chosen
rigidity may differ. After identifying the two twists, transport modularity
and the Gauss sums by independence of the right duals.
-/

public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory FusionCenter
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

section Comparison
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

theorem centerTwist (p : PivotalStructure C) [PivotalCategoryB (TensorCat.DrinfeldCenter C)]
    (h : ∀ X : TensorCat.DrinfeldCenter C,
      (TensorCat.DrinfeldCenter.forget C).map (pivotalIso X).hom = p.iso.hom.app X.1) :
    TensorCat.pivotalTwist (TensorCat.DrinfeldCenter C) pivotalIso pivotalIso_naturality =
      (centerBraidingTwist p).θ := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  let Z : Center C := X
  apply Center.ext
  apply (cancel_mono ((Center.forget C).mapIso (drinfeldIso Z)).hom).mp
  have e := centerTwistAut_induced p Z
  rw [← centerDrinfeldIso_underlying, drinfeldIso_hom] at e
  change _ ≫ (drinfeldIso Z).hom.f = ((centerTwistAut p).hom.app Z).f ≫ (drinfeldIso Z).hom.f
  rw [drinfeldIso_hom, e, ← h X]
  have c : ((pivotalIso X).hom ≫ (asIso (TensorCat.drinfeldMorphism X)).inv) ≫
      (asIso (TensorCat.drinfeldMorphism X)).hom = (pivotalIso X).hom := by simp
  exact congrArg (TensorCat.DrinfeldCenter.forget C).map c

end Comparison

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C) (hs : p.IsSpherical)
include hs

/-- R505 specifies the lift by the forgetful functor, which determines its twist. -/
theorem centerModular [CharZero k] :
    TensorCat.IsModular k (centerBraidingTwist p).θ := by
  let := pivotal p
  let := additiveSpherical k p hs
  let := isFusion k C
  have e := TensorCat.isModular_drinfeldCenter_proved k C
  obtain ⟨_, _, q, h, _, hm⟩ := @e.2 (inferInstanceAs (Preadditive (Center C)))
    (inferInstanceAs (Linear k (Center C))) ⟨fun f g => rfl, fun a f => rfl⟩
  rw [centerTwist p h] at hm
  exact (isModular_iff_of_rightRigid k
    (inferInstanceAs (RightRigidCategory (TensorCat.DrinfeldCenter C))) _ _).mp hm

/-- R562 in arbitrary characteristic, on the twist defined by CatLib's center pivot. -/
theorem centerModularGaussSums (nz : FusionCategory.intrinsicDim k C ≠ 0) :
    let θ := (centerBraidingTwist p).θ
    TensorCat.IsModular k θ ∧
      TensorCat.gaussSum k θ 1 = FusionCategory.intrinsicDim k C ∧
      TensorCat.gaussSum k θ (-1) = FusionCategory.intrinsicDim k C := by
  let := pivotal p
  let := additiveSpherical k p hs
  let := isFusion k C
  have d := sphericalDim k p hs
  have e := TensorCat.DrinfeldCenter.isFusion_and_isModular_proved k C (d ▸ nz)
  obtain ⟨_, _, _, _, _, hm, _, hp, hn⟩ := @e.2 (inferInstanceAs (Preadditive (Center C)))
    (inferInstanceAs (Linear k (Center C))) ⟨fun f g => rfl, fun a f => rfl⟩
  have t := centerTwist p (fun _ => rfl)
  rw [t] at hm hp hn
  let r : RightRigidCategory (Center C) := inferInstanceAs (RightRigidCategory (TensorCat.DrinfeldCenter C))
  exact ⟨(isModular_iff_of_rightRigid k r _ _).mp hm,
    (TensorCat.gaussSum_eq_of_rightRigid k centerRigid.toRightRigidCategory r
      (centerBraidingTwist p).θ _).trans (hp.trans d),
    (TensorCat.gaussSum_eq_of_rightRigid k centerRigid.toRightRigidCategory r
      (centerBraidingTwist p).θ _).trans (hn.trans d)⟩

end CatLib.QuantumTopology
