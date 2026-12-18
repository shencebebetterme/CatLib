/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:43:24 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Formula

/-! # Four twists characterizing the relative modular object -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category Limits TensorFunctor
open Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I) {G : C ⥤ D} (b : I ⊣ G)

open Functor

variable [RigidCategory D]

def atUnitLeft (V : D) : (F ⋙ tensorLeft V).obj (𝟙_ C) ≅ V :=
  whiskerLeftIso V (εIso F).symm ≪≫ ρ_ V

def undual {X Y : D} (e : (Xᘁ : D) ≅ (Yᘁ : D)) : X ≅ Y :=
  leftDualIso (HasRightDual.exact (X := X)) (exactPairingCongrRight (X := Y) e)

include a in
theorem inverse_unique {X Y : D} (e : tensorRight (Xᘁ) ⋙ I ≅ L)
    (d : tensorRight (Yᘁ) ⋙ I ≅ L) : Nonempty (X ≅ Y) := by
  let u := (a.comp (tensorRightAdjunction X (Xᘁ))).ofNatIsoRight e
  let v := (a.comp (tensorRightAdjunction Y (Yᘁ))).ofNatIsoRight d
  exact ⟨(atUnit (F := F) X).symm ≪≫ (u.leftAdjointUniq v).app _ ≪≫ atUnit (F := F) Y⟩

include a in
theorem inverse_left_unique {X Y : D} (e : tensorLeft (Xᘁ) ⋙ I ≅ L)
    (d : tensorLeft (Yᘁ) ⋙ I ≅ L) : Nonempty (X ≅ Y) := by
  let u := (a.comp (tensorLeftAdjunction (Xᘁ) ((Xᘁ)ᘁ))).ofNatIsoRight e
  let v := (a.comp (tensorLeftAdjunction (Yᘁ) ((Yᘁ)ᘁ))).ofNatIsoRight d
  exact ⟨undual (undual ((atUnitLeft (F := F) _).symm ≪≫
    (u.leftAdjointUniq v).app _ ≪≫ atUnitLeft (F := F) _))⟩

include l in
theorem left_unique {X Y : D} (e : tensorLeft X ⋙ L ≅ I)
    (d : tensorLeft Y ⋙ L ≅ I) : Nonempty (X ≅ Y) := by
  let u := ((tensorLeftAdjunction (ᘁX) X).comp l).ofNatIsoLeft e
  let v := ((tensorLeftAdjunction (ᘁY) Y).comp l).ofNatIsoLeft d
  let i : (ᘁX : D) ≅ (ᘁY : D) := (atUnitLeft (F := F) _).symm ≪≫
    (u.rightAdjointUniq v).app _ ≪≫ atUnitLeft (F := F) _
  exact ⟨rightDualIso (HasLeftDual.exact (Y := X)) (exactPairingCongrLeft (Y := Y) i)⟩

variable [RigidCategory C] {X : D}
include l a in
theorem twistLeft (h : IsRelative L I X) (hx : IsTensorInvertible X) :
    Nonempty (tensorLeft X ⋙ L ≅ I) := by
  obtain ⟨e⟩ := h
  let b := further l e
  let W := (F ⋙ tensorRight (Xᘁ)).obj (𝟙_ C)
  let i : W ≅ (Xᘁ : D) := atUnit (F := F) _
  let j : X ≅ (Wᘁ : D) := (hx.dual (Xᘁ)).dualIso X _ ≪≫
    rightDualIso (exactPairingCongrLeft (Y := (((Xᘁ : D)ᘁ) : D)) i) (HasRightDual.exact (X := W))
  exact ⟨isoWhiskerRight ((tensoringLeft D).mapIso j) L ≪≫ comparisonLeft l a b⟩

omit [MonoidalCategory C] [RigidCategory C] in
theorem untwist (h : IsRelative L I X) (hx : IsTensorInvertible X) :
    Nonempty (tensorRight (Xᘁ) ⋙ I ≅ L) := by
  obtain ⟨e⟩ := h
  obtain ⟨_,_⟩ := hx.pairing_isIso (Xᘁ)
  let E := tensorRightEquivalenceOfInverse (asIso (η_ X (Xᘁ))).symm (asIso (ε_ X (Xᘁ)))
  exact ⟨isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight E.counitIso L ≪≫ L.leftUnitor⟩

include l a in
theorem untwistLeft (h : IsRelative L I X) (hx : IsTensorInvertible X) :
    Nonempty (tensorLeft (Xᘁ) ⋙ I ≅ L) := by
  obtain ⟨e⟩ := twistLeft l a h hx
  obtain ⟨_,_⟩ := hx.pairing_isIso (Xᘁ)
  let E := tensorLeftEquivalenceOfInverse (asIso (η_ X (Xᘁ))).symm (asIso (ε_ X (Xᘁ)))
  exact ⟨isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight E.counitIso L ≪≫ L.leftUnitor⟩

end CatLib.RelativeModular
