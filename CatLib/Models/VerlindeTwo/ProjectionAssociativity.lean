/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:42:22 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.AlcoveAssociator
public import CatLib.Models.VerlindeTwo.AssociatorNaturality

/-! # Associativity of the projection of tensor modules -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open QuantumSL2.Generators.Summand (tensorMap tensorAssoc)
open CategoryTheory MonoidalCategory
set_option maxHeartbeats 1100000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c : Weight)
local notation "P" => project hq
local notation "W" => alcove hq
local notation "T" => tensorModules hq

theorem paths_on_alcove :
    quantumPath hq (W a) (W b) (W c) = gradedPath hq (W a) (W b) (W c) := by
  let r := ((quotientTensor hq).obj (V hq a)).mapIso ((P).mapIso (tensorPairIso hq b c)) ≪≫
    (P).mapIso (tensorRightIso hq a b c)
  apply (cancel_mono r.hom).mp
  change quantumPath hq (W a) (W b) (W c) ≫ (P).map (tensorMap (𝟙 (W a)) (tensorPairIso hq b c).hom) ≫
    (P).map (tensorRightIso hq a b c).hom = gradedPath hq (W a) (W b) (W c) ≫ (P).map (tensorMap (𝟙 (W a))
      (tensorPairIso hq b c).hom) ≫ (P).map (tensorRightIso hq a b c).hom
  have h := congrArg (P).map (tensorAssoc_alcove hq a b c)
  simp only [Functor.map_comp] at h
  simp only [quantumPath, gradedPath, Category.assoc, h]
  have e := associator_on_alcove hq a b c
  rw [leftCoordinates, rightCoordinates, ← tensorModules_weights, ← tensorModules_weights] at e
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id, id_tensorHom,
    Functor.mapIso_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    naturality_left_assoc, naturality_right_assoc, projectedAssoc] at e
  exact e

/-- The associativity diagram for the projection to the quantum trace quotient. -/
theorem projection_associativity (X Y Z : Summand hq) :
    ((T) X Y).hom ▷ (P).obj Z ≫ ((T) (tensorObj X Y) Z).hom ≫ (P).map (tensorAssoc X Y Z).hom =
      (α_ _ _ _).hom ≫ (P).obj X ◁ ((T) Y Z).hom ≫ ((T) X (tensorObj Y Z)).hom :=
  associativity_of_alcove hq (paths_on_alcove hq) X Y Z

end CatLib.VerlindeTwo.Summand
