/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:32:03 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Adjunction

/-! # Lifting adjunctions to pivotal covers -/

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
variable [LeftRigidCategory C]

section Right
variable (a : F ⊣ G)

def coinduce (Y : PivotalPair D) : PivotalPair C :=
  ⟨G.obj Y.obj,G.mapIso Y.lift ≪≫ (asIso (rightMate a Y.obj)).symm⟩

theorem coinduce_iff (X : PivotalPair C) (Y : PivotalPair D) (f : X.obj ⟶ G.obj Y.obj) :
    f ≫ (coinduce a Y).lift.hom = X.lift.hom ≫ (S).map f ↔
      (a.homEquiv _ _).symm f ≫ Y.lift.hom =
        (image F X).lift.hom ≫ (T).map ((a.homEquiv _ _).symm f) := by
  rw [← cancel_mono (rightMate a Y.obj)]
  change (f ≫ G.map Y.lift.hom ≫ inv (rightMate a Y.obj)) ≫ _ = _ ↔ _
  rw [assoc,assoc,IsIso.inv_hom_id,comp_id,assoc,rightMate_eq,← a.homEquiv_naturality_left]
  rw [← (a.homEquiv _ _).symm.injective.eq_iff, Equiv.symm_apply_apply,
    a.homEquiv_naturality_right_symm]
  change _ = _ ↔ _ = (F.map X.lift.hom ≫ (d X.obj).hom) ≫ _
  rw [assoc]

def coinduceEquiv (X : PivotalPair C) (Y : PivotalPair D) :
    ((map F).obj X ⟶ Y) ≃ (X ⟶ coinduce a Y) where
  toFun f := ⟨a.homEquiv _ _ f.1, (coinduce_iff a X Y _).mpr (by
    rw [Equiv.symm_apply_apply]; exact f.2)⟩
  invFun g := ⟨(a.homEquiv _ _).symm g.1, (coinduce_iff a X Y _).mp g.2⟩
  left_inv f := Subtype.ext ((a.homEquiv _ _).symm_apply_apply f.1)
  right_inv g := Subtype.ext ((a.homEquiv _ _).apply_symm_apply g.1)

/-- Theorem 4.10 for a right adjoint. -/
def liftRight : Σ H : PivotalPair D ⥤ PivotalPair C, map F ⊣ H := by
  have h (X X' : PivotalPair C) (Y : PivotalPair D) (f : X ⟶ X') (g : (map F).obj X' ⟶ Y) :
      coinduceEquiv a X Y ((map F).map f ≫ g) = f ≫ coinduceEquiv a X' Y g :=
    Subtype.ext (a.homEquiv_naturality_left f.1 g.1)
  exact ⟨Adjunction.rightAdjointOfEquiv (coinduceEquiv a) h,
    Adjunction.adjunctionOfEquivRight (coinduceEquiv a) h⟩

end Right

section Left
variable (a : G ⊣ F)

def induce (Y : PivotalPair D) : PivotalPair C :=
  ⟨G.obj Y.obj,G.mapIso Y.lift ≪≫ asIso (leftMate a Y.obj)⟩

theorem induce_iff (Y : PivotalPair D) (X : PivotalPair C) (f : G.obj Y.obj ⟶ X.obj) :
    f ≫ X.lift.hom = (induce a Y).lift.hom ≫ (S).map f ↔
      a.homEquiv _ _ f ≫ (image F X).lift.hom =
        Y.lift.hom ≫ (T).map (a.homEquiv _ _ f) := by
  change _ = (G.map Y.lift.hom ≫ leftMate a Y.obj) ≫ _ ↔ _
  rw [assoc,leftMate_eq,← a.homEquiv_naturality_left_symm,
    ← (a.homEquiv _ _).injective.eq_iff,Equiv.apply_symm_apply,a.homEquiv_naturality_right]
  rw [← cancel_mono (d X.obj).hom,assoc,assoc,assoc,Iso.inv_hom_id,comp_id]
  rfl

def induceEquiv (Y : PivotalPair D) (X : PivotalPair C) :
    (induce a Y ⟶ X) ≃ (Y ⟶ (map F).obj X) where
  toFun f := ⟨a.homEquiv _ _ f.1, (induce_iff a Y X _).mp f.2⟩
  invFun g := ⟨(a.homEquiv _ _).symm g.1, (induce_iff a Y X _).mpr (by
    rw [Equiv.apply_symm_apply]; exact g.2)⟩
  left_inv f := Subtype.ext ((a.homEquiv _ _).symm_apply_apply f.1)
  right_inv g := Subtype.ext ((a.homEquiv _ _).apply_symm_apply g.1)

/-- Theorem 4.10 for a left adjoint. -/
def liftLeft : Σ H : PivotalPair D ⥤ PivotalPair C, H ⊣ map F := by
  have h (Y : PivotalPair D) (X X' : PivotalPair C) (g : X ⟶ X') (f : induce a Y ⟶ X) :
      induceEquiv a Y X' (f ≫ g) = induceEquiv a Y X f ≫ (map F).map g :=
    Subtype.ext (a.homEquiv_naturality_right f.1 g.1)
  exact ⟨Adjunction.leftAdjointOfEquiv (induceEquiv a) h,
    Adjunction.adjunctionOfEquivLeft (induceEquiv a) h⟩

end Left


end CatLib.FusionCenter.PivotalPair
