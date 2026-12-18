/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:16:17 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PivotalPair
public import CatLib.TensorCategory.Pivotal.Restriction

/-! # The tautological pivot on the pivotal cover -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

instance rightRigid : RightRigidCategory (PivotalPair C) where
  rightDual X := { rightDual := dual X, exact := pairing X }

def bidual (X : PivotalPair C) : X ≅ (doubleDual (PivotalPair C)).obj X :=
  isoMk X.lift rfl

instance leftRigid : LeftRigidCategory (PivotalPair C) where
  leftDual X := {
    leftDual := dual X
    exact := @exactPairingCongrRight (PivotalPair C) _ _ (dual X) X (dual (dual X))
      (pairing (dual X)) (bidual X) }

instance rigid : RigidCategory (PivotalPair C) where
  rightDual := rightRigid.rightDual
  leftDual := leftRigid.leftDual

/-- Shimizu, Theorem 4.2. The isomorphism carried by each pair is its pivot. -/
def pivotal (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :
    PivotalStructure (PivotalPair C) where
  iso := NatIso.ofComponents bidual fun f => Subtype.ext f.2
  tensor _ _ := Subtype.ext rfl

theorem pivotal_dim (X : PivotalPair C) :
    ((pivotal C).dim X).asHom.1 = (leftQuantumTrace X.lift.hom).asHom := rfl

variable (F : C ⥤ D) [F.Monoidal]

/-- Formula (4.2) for an individual pivotal object. -/
def image (X : PivotalPair C) : PivotalPair D :=
  ⟨F.obj X.obj, F.mapIso X.lift ≪≫ doubleComparison F X.obj⟩

/-- The image lift can be computed with any two pairings presenting the given lift. -/
theorem image_pairings {X : C} (P : Pairings X) :
    (image F ⟨X, P.liftIso⟩).lift.hom = (push F P).liftIso.hom := by
  let Q := Pairings.ofLift P.liftIso
  obtain ⟨g,h⟩ := (compatible_iff Q P (𝟙 X)).mpr (by
    simp only [id_comp, CategoryTheory.Functor.map_id, comp_id, Q, Pairings.liftIso_ofLift])
  have e := push_natural F Q P _ g h
  simp only [F.map_id, id_comp, CategoryTheory.Functor.map_id, comp_id, Q, push_ofLift] at e
  exact e.symm

theorem image_natural {X Y : PivotalPair C} (f : X ⟶ Y) :
    F.map f.1 ≫ (image F Y).lift.hom =
      (image F X).lift.hom ≫ (doubleDual D).map (F.map f.1) := by
  obtain ⟨g,h⟩ := (compatible_iff (Pairings.ofLift X.lift) (Pairings.ofLift Y.lift) f.1).mpr
    (by rw [Pairings.liftIso_ofLift,Pairings.liftIso_ofLift]; exact f.2)
  have e := push_natural F _ _ _ g h
  rw [push_ofLift, push_ofLift] at e
  exact e

theorem image_tensor (X Y : PivotalPair C) :
    μ F X.obj Y.obj ≫ (image F (X ⊗ Y)).lift.hom =
      (image F X ⊗ image F Y).lift.hom ≫ (doubleDual D).map (μ F X.obj Y.obj) := by
  have e := push_tensor F (Pairings.ofLift X.lift) (Pairings.ofLift Y.lift)
  rw [← image_pairings, Pairings.liftIso_tensor, Pairings.liftIso_ofLift,
    Pairings.liftIso_ofLift, push_ofLift, push_ofLift, ← assoc _ (doubleDualTensor _ _).hom] at e
  exact e


theorem image_unit :
    ε F ≫ (image F (𝟙_ (PivotalPair C))).lift.hom =
      (doubleDualUnit (C := D)).hom ≫ (doubleDual D).map (ε F) := by
  have h : Compatible Pairings.unit (push F Pairings.unit) (ε F) (η F) := by
    constructor
    · change η F ▷ (𝟙_ D) ≫ (ρ_ _).hom =
        F.obj (𝟙_ C) ◁ ε F ≫ μ F _ _ ≫ F.map (ρ_ _).hom ≫ η F
      rw [rightUnitor_naturality, Functor.LaxMonoidal.right_unitality F, assoc, assoc]
    · change ε F ▷ F.obj (𝟙_ C) ≫ μ F _ _ ≫ F.map (ρ_ _).hom ≫ η F =
        (𝟙_ D) ◁ η F ≫ (ρ_ _).hom
      rw [← unitors_equal, ← unitors_equal, leftUnitor_naturality,
        Functor.LaxMonoidal.left_unitality F, assoc, assoc]
  have e := (compatible_iff _ _ _).mp ⟨_, h⟩
  rw [← image_pairings] at e
  exact e

end CatLib.FusionCenter.PivotalPair
