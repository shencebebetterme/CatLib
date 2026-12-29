/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:43:49 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Vacuum
public import CatLib.Models.VerlindeTwo.AssociatorNaturality

/-! # Compatibility of the tensor quotient with the two unitors -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open QuantumSL2.Generators.Summand (tensorLeftUnit tensorRightUnit tensorLeftUnit_naturality tensorRightUnit_naturality)
open CategoryTheory MonoidalCategory Weight
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a : Weight)
local notation "Q" => Quotient hq
local notation "P" => project hq
local notation "W" => alcove hq
local notation "T" => tensorModules hq
local notation "U" => vacuumIso hq

theorem left_unit_on_alcove :
    (λ_ (V hq a)).hom = (U).hom ▷ V hq a ≫
      ((T) (W vacuum) (W a)).hom ≫ (P).map (tensorLeftUnit (W a)).hom := by
  have h := embed_extract hq vacuum a a (by cases a <;> decide)
  rw [embed_vacuum_left, Category.assoc, Iso.inv_comp_eq] at h
  rw [tensorLeftUnit_alcove, (P).map_comp]
  simpa only [extract, ← tensorModules_weights, channelProj, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Category.comp_id] using h.symm

theorem right_unit_on_alcove :
    (ρ_ (V hq a)).hom = V hq a ◁ (U).hom ≫
      ((T) (W a) (W vacuum)).hom ≫ (P).map (tensorRightUnit (W a)).hom := by
  have h := embed_extract hq a vacuum a (by cases a <;> decide)
  rw [embed_vacuum_right, Category.assoc, Iso.inv_comp_eq] at h
  rw [tensorRightUnit_alcove, (P).map_comp]
  simpa only [extract, ← tensorModules_weights, channelProj, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Category.comp_id] using h.symm

theorem projection_left_unit (X : Summand hq) :
    (λ_ ((P).obj X)).hom = (U).hom ▷ (P).obj X ≫
      ((T) (W vacuum) X).hom ≫ (P).map (tensorLeftUnit X).hom := by
  apply alcove_ext hq (tensorLeft (𝟙_ Q)) (X := X)
  intro a f
  change 𝟙_ Q ◁ (P).map f ≫ _ = 𝟙_ Q ◁ (P).map f ≫ _
  rw [leftUnitor_naturality, whisker_exchange_assoc, naturality_left_assoc,
    left_unit_on_alcove]
  simp only [Category.assoc]
  apply congrArg (_ ≫ ·)
  apply congrArg (_ ≫ ·)
  have e := congrArg (P).map (tensorLeftUnit_naturality f)
  rw [(P).map_comp, (P).map_comp] at e
  exact e.symm

theorem projection_right_unit (X : Summand hq) :
    (ρ_ ((P).obj X)).hom = (P).obj X ◁ (U).hom ≫
      ((T) X (W vacuum)).hom ≫ (P).map (tensorRightUnit X).hom := by
  apply alcove_ext hq (tensorRight (𝟙_ Q)) (X := X)
  intro a f
  change (P).map f ▷ 𝟙_ Q ≫ _ = (P).map f ▷ 𝟙_ Q ≫ _
  rw [rightUnitor_naturality, ← whisker_exchange_assoc, naturality_right_assoc,
    right_unit_on_alcove]
  simp only [Category.assoc]
  apply congrArg (_ ≫ ·)
  apply congrArg (_ ≫ ·)
  have e := congrArg (P).map (tensorRightUnit_naturality f)
  rw [(P).map_comp, (P).map_comp] at e
  exact e.symm

end CatLib.VerlindeTwo.Summand
