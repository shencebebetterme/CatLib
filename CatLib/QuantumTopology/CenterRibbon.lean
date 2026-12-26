/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:10:57 +08:00
-/
module

public import CatLib.QuantumTopology.GaussSums
public import CatLib.QuantumTopology.Pivotal
public import CatLib.TensorCategory.Center.Fusion.InducedPivotal
import CatLib.TensorCategory.Center.Fusion.Theorems
import CatLib.TensorCategory.DrinfeldCenterModular.Theorems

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
open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

section Comparison
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

theorem centerTwist (p : PivotalStructure C) [PivotalStructure (CatLib.TensorCategory.DrinfeldCenter C)]
    (h : ∀ X : CatLib.TensorCategory.DrinfeldCenter C,
      (CatLib.TensorCategory.DrinfeldCenter.forget C).map (pivotalIso X).hom = p.iso.hom.app X.1) :
    CatLib.TensorCategory.pivotalTwist (CatLib.TensorCategory.DrinfeldCenter C) pivotalIso pivotalIso_naturality =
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
  have c : ((pivotalIso X).hom ≫ (asIso (CatLib.TensorCategory.drinfeldMorphism X)).inv) ≫
      (asIso (CatLib.TensorCategory.drinfeldMorphism X)).hom = (pivotalIso X).hom := by simp
  exact congrArg (CatLib.TensorCategory.DrinfeldCenter.forget C).map c

end Comparison

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C) (hs : p.IsSpherical)
include hs

/-- R505 specifies the lift by the forgetful functor, which determines its twist. -/
theorem centerModular [CharZero k] :
    CatLib.TensorCategory.IsModular k (centerBraidingTwist p).θ := by
  let := p
  let := additiveSpherical k p hs
  let := AdmitsFusion.ofExisting k C
  have e := CatLib.TensorCategory.isModular_drinfeldCenter_proved k C
  obtain ⟨_, _, q, h, _, hm⟩ := @e.2 (inferInstanceAs (Preadditive (Center C)))
    (inferInstanceAs (Linear k (Center C))) ⟨fun f g => rfl, fun a f => rfl⟩
  rw [centerTwist p h] at hm
  exact (isModular_iff_of_rightRigid k
    (inferInstanceAs (RightRigidCategory (CatLib.TensorCategory.DrinfeldCenter C))) _ _).mp hm

/-- R562 in arbitrary characteristic, on the twist defined by CatLib's center pivot. -/
theorem centerModularGaussSums (nz : FusionCategory.intrinsicDim k C ≠ 0) :
    let θ := (centerBraidingTwist p).θ
    CatLib.TensorCategory.IsModular k θ ∧
      CatLib.TensorCategory.gaussSum k θ 1 = FusionCategory.intrinsicDim k C ∧
      CatLib.TensorCategory.gaussSum k θ (-1) = FusionCategory.intrinsicDim k C := by
  let := p
  let := additiveSpherical k p hs
  let := AdmitsFusion.ofExisting k C
  have d := sphericalDim k p hs
  have e := CatLib.TensorCategory.DrinfeldCenter.isFusion_and_isModular_proved k C (d ▸ nz)
  obtain ⟨_, _, _, _, _, hm, _, hp, hn⟩ := @e.2 (inferInstanceAs (Preadditive (Center C)))
    (inferInstanceAs (Linear k (Center C))) ⟨fun f g => rfl, fun a f => rfl⟩
  have t := centerTwist p (fun _ => rfl)
  rw [t] at hm hp hn
  let r : RightRigidCategory (Center C) := inferInstanceAs (RightRigidCategory (CatLib.TensorCategory.DrinfeldCenter C))
  exact ⟨(isModular_iff_of_rightRigid k r _ _).mp hm,
    (CatLib.TensorCategory.gaussSum_eq_of_rightRigid k centerRigid.toRightRigidCategory r
      (centerBraidingTwist p).θ _).trans (hp.trans d),
    (CatLib.TensorCategory.gaussSum_eq_of_rightRigid k centerRigid.toRightRigidCategory r
      (centerBraidingTwist p).θ _).trans (hn.trans d)⟩

end CatLib.QuantumTopology
