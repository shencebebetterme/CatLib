/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:03:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixedTwistActions
public import CatLib.FusionCategory.Frobenius.BlockTraces
public import CatLib.FusionCategory.Frobenius.BraidRetract
public import CatLib.FusionCategory.Frobenius.FullPeriod
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Two adjacent pure braids and the two mixed twist letters -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open Disk Disk.Slots

/-- The Artin indexing starts with the rightmost crossing. -/
def adjacentPair : FreeGroup (Fin 2) →* TriplePure := pairHom (Disk.Slots.adjacent 1) (Disk.Slots.adjacent 0)

theorem adjacent_val (i : Fin 2) :
    (Disk.Slots.adjacent i).val = ArtinBraid.generator 3 i ^ 2 := by
  change Intervals.twist (strand 3) i.val 2 = _
  rw [Intervals.twist_two,strand,dite_eq_left (by omega)]

variable (X S : C)

def pairAction : FreeGroup (Fin 2) →* End (BraidPadding.word X 3) :=
  Aut.toEnd.comp ((action X (𝟙_ C) 3).comp (TriplePure.subtype.comp adjacentPair))

theorem pair_left :
    (pairAction X (FreeGroup.of 0)).asHom =
      ((lastCrossing X (𝟙_ C)).hom ▷ X) ≫ ((lastCrossing X (𝟙_ C)).hom ▷ X) := by
  simp only [pairAction,MonoidHom.comp_apply,adjacentPair,pairHom_first,Subgroup.subtype_apply,
    adjacent_val,sq,map_mul]
  erw [action_generator]
  rfl

theorem pair_right :
    (pairAction X (FreeGroup.of 1)).asHom =
      (lastCrossing X (𝟙_ C ⊗ X)).hom ≫ (lastCrossing X (𝟙_ C ⊗ X)).hom := by
  simp only [pairAction,MonoidHom.comp_apply,adjacentPair,pairHom_second,Subgroup.subtype_apply,
    adjacent_val,sq,map_mul]
  erw [action_generator]
  rfl

def forgetUnit : BraidPadding.word X 3 ≅ ((X ⊗ X) ⊗ X) :=
  whiskerRightIso (whiskerRightIso (λ_ X) X) X

theorem pair_comparison (g : FreeGroup (Fin 2)) :
    (pairAction X g).asHom ≫ (forgetUnit X).hom =
      (forgetUnit X).hom ≫ (letters X X X g).asHom := by
  refine free_intertwines _ _ _ ?_ ?_ g
  · rw [pair_left,letter_zero]
    simp only [lastCrossing,turn,forgetUnit,Iso.trans_hom,whiskerLeftIso_hom,
      whiskerRightIso_hom,Iso.symm_hom]
    monoidal
  rw [pair_right,letter_one]
  simp only [lastCrossing,turn,forgetUnit,Iso.trans_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.symm_hom]
  monoidal

theorem pair_split (ss : (mixed X X X S).IsSemisimpleRepresentation) :
    Representation.IsSemisimpleRepresentation
      (((multiplicities X S 3).comp TriplePure.subtype).comp adjacentPair) := by
  refine by_embedding _ _ (Linear.rightComp ℂ S (forgetUnit X).hom) ?_ ?_ ss
  · exact fun f g h => (cancel_mono (forgetUnit X).hom).mp h
  intro g v
  change (v ≫ (pairAction X g).asHom) ≫ (forgetUnit X).hom =
    (v ≫ (forgetUnit X).hom) ≫ (letters X X X g).asHom
  rw [Category.assoc,pair_comparison,Category.assoc]

end Cable


end CatLib.Frobenius.Growth
