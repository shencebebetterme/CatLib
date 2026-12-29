/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:36:25 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TreeTransport
public import CatLib.Models.VerlindeTwo.TensorAgreement

/-! # The two bracketings of three Weyl modules in tensor coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open QuantumSL2.Generators.Summand (tensorMap)
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c d e u v : Weight)
local notation "P" => project hq
local notation "W" => alcove hq
local notation "T" => tensorModules hq

def leftCoordinates :
    (V hq a ⊗ V hq b) ⊗ V hq c ≅ (P).obj (leftTriple hq a b c) :=
  (tensorPair hq a b ⊗ᵢ Iso.refl _) ≪≫ (T) (pair hq a b) (W c) ≪≫
    (P).mapIso (tensorLeftIso hq a b c)

def rightCoordinates :
    V hq a ⊗ (V hq b ⊗ V hq c) ≅ (P).obj (rightTriple hq a b c) :=
  (Iso.refl _ ⊗ᵢ tensorPair hq b c) ≪≫ (T) (W a) (pair hq b c) ≪≫
    (P).mapIso (tensorRightIso hq a b c)

@[reassoc] theorem naturality_right (X Y Z : Summand hq) (f : X ⟶ Y) :
    (P).map f ▷ (P).obj Z ≫ ((T) Y Z).hom =
      ((T) X Z).hom ≫ (P).map (tensorMap f (𝟙 Z)) := by
  simpa using tensorModules_naturality hq f (𝟙 Z)

@[reassoc] theorem naturality_left (X Y Z : Summand hq) (f : Y ⟶ Z) :
    (P).obj X ◁ (P).map f ≫ ((T) X Z).hom =
      ((T) X Y).hom ≫ (P).map (tensorMap (𝟙 X) f) := by
  simpa using tensorModules_naturality hq (𝟙 X) f

@[reassoc] theorem leftCoordinates_embed :
    embed hq u c d ≫ embed hq a b u ▷ V hq c ≫ (leftCoordinates hq a b c).hom =
      channelInc hq u c d ≫ appendInc hq a b c u := by
  simp only [leftCoordinates, embed, appendInc, rawAppendInc_eq, channelInc,
    Iso.trans_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id, Functor.mapIso_hom,
    Category.assoc, comp_whiskerRight, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  rw [naturality_right_assoc, ← tensorModules_weights hq u c]
  simp

@[reassoc] theorem rightCoordinates_extract :
    (rightCoordinates hq a b c).hom ≫ prependProj hq a b c v ≫ channelProj hq a v e =
      V hq a ◁ extract hq b c v ≫ extract hq a v e := by
  simp only [rightCoordinates, extract, prependProj, rawPrependProj_eq, channelProj,
    Iso.trans_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom, Functor.mapIso_hom,
    Category.assoc, whiskerLeft_comp, Functor.map_comp, Iso.hom_inv_id_map_assoc]
  rw [← tensorModules_weights hq a v]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, naturality_left_assoc]

end CatLib.VerlindeTwo.Summand
