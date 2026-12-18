/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:31:02 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Comparison

/-! # Comparing both adjoints with the double dual -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

variable {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C}
local notation "S" => doubleDual C
local notation "T" => doubleDual D
local notation "d" => doubleComparison F

section Right
variable (a : F ⊣ G)

/-- Mate of the double-dual comparison at the counit. -/
def rightMate (Y : D) : (S).obj (G.obj Y) ⟶ G.obj ((T).obj Y) :=
  a.homEquiv _ _ ((d (G.obj Y)).hom ≫ (T).map (a.counit.app Y))

theorem rightMate_eq {X : C} {Y : D} (f : X ⟶ G.obj Y) :
    (S).map f ≫ rightMate a Y =
      a.homEquiv _ _ ((d X).hom ≫ (T).map ((a.homEquiv _ _).symm f)) := by
  rw [rightMate, ← a.homEquiv_naturality_left, comparison_natural_assoc,
    Adjunction.homEquiv_counit, (T).map_comp]

instance [LeftRigidCategory C] (Y : D) : IsIso (rightMate a Y) := by
  apply isIso_of_yoneda_map_bijective
  intro Z
  let X := (ᘁ(ᘁZ) : C)
  let e : (S).obj X ≅ Z := doublePreimage Z
  let i : (X ⟶ G.obj Y) ≃ (Z ⟶ (S).obj (G.obj Y)) :=
    ((doubleDualFullyFaithful C).homEquiv).trans e.homFromEquiv
  let j : (X ⟶ G.obj Y) ≃ (Z ⟶ G.obj ((T).obj Y)) :=
    (a.homEquiv X Y).symm.trans <| (doubleDualFullyFaithful D).homEquiv.trans <|
      (d X).homFromEquiv.symm.trans <| (a.homEquiv _ _).trans e.homFromEquiv
  suffices (fun f : Z ⟶ (S).obj (G.obj Y) => f ≫ rightMate a Y) = i.symm.trans j by
    rw [this]
    exact (i.symm.trans j).bijective
  funext f
  obtain ⟨g,rfl⟩ := i.surjective f
  change _ = j (i.symm (i g))
  rw [i.symm_apply_apply]
  change (e.inv ≫ (S).map g) ≫ _ = e.inv ≫ _
  rw [assoc,rightMate_eq]
  rfl

end Right

section Left
variable (a : G ⊣ F)

/-- The dual mate at the unit. -/
def leftMate (Y : D) : G.obj ((T).obj Y) ⟶ (S).obj (G.obj Y) :=
  (a.homEquiv _ _).symm ((T).map (a.unit.app Y) ≫ (d (G.obj Y)).inv)

theorem leftMate_eq {X : C} {Y : D} (f : G.obj Y ⟶ X) :
    leftMate a Y ≫ (S).map f =
      (a.homEquiv _ _).symm ((T).map (a.homEquiv _ _ f) ≫ (d X).inv) := by
  rw [leftMate, ← a.homEquiv_naturality_right_symm, Adjunction.homEquiv_unit, (T).map_comp]
  apply congrArg (a.homEquiv _ _).symm
  apply (cancel_mono (d X).hom).mp
  simp only [assoc,comparison_natural, Iso.inv_hom_id,comp_id,Iso.inv_hom_id_assoc]

instance [LeftRigidCategory C] (Y : D) : IsIso (leftMate a Y) := by
  apply isIso_of_coyoneda_map_bijective
  intro Z
  let X := (ᘁ(ᘁZ) : C)
  let e : (S).obj X ≅ Z := doublePreimage Z
  let i : (G.obj Y ⟶ X) ≃ ((S).obj (G.obj Y) ⟶ Z) :=
    ((doubleDualFullyFaithful C).homEquiv).trans e.homToEquiv
  let j : (G.obj Y ⟶ X) ≃ (G.obj ((T).obj Y) ⟶ Z) :=
    (a.homEquiv Y X).trans <| (doubleDualFullyFaithful D).homEquiv.trans <|
      (d X).homToEquiv.symm.trans <| (a.homEquiv _ _).symm.trans e.homToEquiv
  suffices (fun f : (S).obj (G.obj Y) ⟶ Z => leftMate a Y ≫ f) = i.symm.trans j by
    rw [this]
    exact (i.symm.trans j).bijective
  funext f
  obtain ⟨g,rfl⟩ := i.surjective f
  change _ = j (i.symm (i g))
  rw [i.symm_apply_apply]
  change _ ≫ (S).map g ≫ e.hom = _ ≫ e.hom
  rw [← assoc,leftMate_eq]
  rfl

end Left


end CatLib.FusionCenter.PivotalPair
