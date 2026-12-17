/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:49:42 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.BraidedRadfordPairing
public import CatLib.TensorCategory.Distinguished.BraidedRadfordDrinfeld
public import CatLib.TensorCategory.Distinguished.Radford
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The Radford isomorphism in a braided finite tensor category

In (8.36) EGNO's distinguished object is the dual of the Chapter 6
object D. Its last evaluation is therefore the cap Dᘁ ⊗ D → 𝟙.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory BraidedCategory Limits
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C] [BraidedCategory C]
  {D : C}
namespace Pairing
variable (t : Pairing k D)

theorem crossing_drinfeld (X L R U V : C) [ExactPairing L X] [ExactPairing X R]
    [ExactPairing U L] [ExactPairing R V] :
    (t.crossing X L R U V).hom = (β_ U D).hom ≫
      D ◁ ((reverseDrinfeld U L X).hom ≫ (drinfeld X R V).hom) := by
  apply t.crossing_of_braiding X L R U V (reverseDrinfeld L X R).hom
  · simpa only [Category.assoc] using reverseDrinfeld_cup L X R
  · rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc,
      ← whisker_exchange_assoc (drinfeld X R V).hom (reverseDrinfeld L X R).hom,
      reverseDrinfeld_mate_inv L X R V, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
      whiskerLeft_id, Category.id_comp, reverseDrinfeld_cap, Iso.hom_inv_id_assoc]

include t in
/-- An object representing the projective Hom pairing belongs to the
symmetric center, as seen by evaluating the same crossing with the two
opposite braidings. -/
theorem centralizes (U : C) : Centralizes D U := by
  let L := (Uᘁ : C)
  let X := (Lᘁ : C)
  let R := (Xᘁ : C)
  let V := (Rᘁ : C)
  let a := t.crossing X L R U V
  let j := reverseDrinfeld U L X ≪≫ drinfeld X R V
  have plus := t.crossing_drinfeld X L R U V
  have minus := @crossing_drinfeld k _ C _ _ (reverseBraiding C) D t X L R U V _ _ _ _
  change a.hom = (β_ D U).inv ≫ D ◁ ((drinfeld U L X).hom ≫ (reverseDrinfeld X R V).hom) at minus
  rw [← drinfeld_reverse_comm] at minus
  have same : (β_ U D).hom = (β_ D U).inv :=
    (cancel_mono (whiskerLeftIso D j).hom).mp (plus.symm.trans minus)
  change (β_ D U).hom ≫ (β_ U D).hom = _
  rw [same, Iso.hom_inv_id]

end Pairing

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] [BraidedCategory C] {D : C} (hD : IsDistinguishedObject D)

include hD in
/-- EGNO 8.10.8. The distinguished invertible object of an arbitrary
braided finite tensor category centralizes every object. -/
theorem distinguished_centralizes (X : C) : Centralizes D X := (pairing k hD).centralizes X

end
end CatLib.Radford
