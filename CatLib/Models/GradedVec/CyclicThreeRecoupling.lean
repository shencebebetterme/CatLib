/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.RecouplingDuality
public import CatLib.FusionCategory.FusionChannels.RecouplingTable
public import CatLib.FusionRing.RankThree.Tables

/-! # The orthogonal recoupling for the cyclic group of order three -/

@[expose] public section
namespace CatLib.CyclicThree
open CatLib CategoryTheory

def channels : FusionChannels (Fin 3) where
  unit := 0
  allows a b c := a + b == c
  unit_left := by decide
  unit_right := by decide

def entry (a b c t x y : Fin 3) : ℕ :=
  if a+b = x ∧ x+c = t ∧ b+c = y then 1 else 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem supportInt : ∀ a b c t x y, entry a b c t x y ≠ 0 →
    (channels.allows a b x && channels.allows x c t && channels.allows b c y && channels.allows a y t) = true := by decide +kernel

private theorem rowsInt : ∀ a b c t x y, ∑ z, entry a b c t x z * entry a b c t y z =
    if x = y ∧ (channels.allows a b x && channels.allows x c t) then 1 else 0 := by decide +kernel

private theorem columnsInt : ∀ a b c t x y, ∑ z, entry a b c t z x * entry a b c t z y =
    if x = y ∧ (channels.allows b c x && channels.allows a x t) then 1 else 0 := by decide +kernel

private theorem triangleInt : ∀ a b d, channels.allows a b d → entry a 0 b d a b = 1 := by decide +kernel

private theorem pentagonInt : ∀ a b c d e x p z t,
    ∑ y, entry a b c p x y * entry a y d e p t * entry b c d t y z =
      entry x c d e p z * entry a b z e x t := by decide +kernel

noncomputable section
def recoupling : channels.Recoupling ℂ where
  F a b c t x y := entry a b c t x y
  supported a b c t x y h := supportInt _ _ _ _ _ _ (by exact_mod_cast h)
  rows a b c t x y := by
    have h := rowsInt a b c t x y
    split_ifs at h ⊢ <;> exact_mod_cast h
  columns a b c t x y := by
    have h := columnsInt a b c t x y
    split_ifs at h ⊢ <;> exact_mod_cast h
  triangle a b d h := by exact_mod_cast triangleInt _ _ _ h
  pentagon a b c d e x p z t := by exact_mod_cast pentagonInt a b c d e x p z t

theorem symbol_real (a b c t x y : Fin 3) :
    star (recoupling.F a b c t x y) = recoupling.F a b c t x y := by simp [recoupling]

abbrev Category := recoupling.Space

instance : RigidCategory Category := by
  have h : ∀ a : Fin 3, entry a (-a) a a 0 0 = 1 := by decide
  apply RecouplingDuality.rigidOfLines recoupling (fun a => -a)
  · intro a
    apply RecouplingDuality.linePairing
    · simp [channels]
    · change ((entry a (-a) a a 0 0 : ℕ) : ℂ) = 1
      rw [h]; norm_num
    · simpa [recoupling,channels] using congrArg (Nat.cast : ℕ → ℂ) (h (-a))
  · intro a
    apply RecouplingDuality.linePairing
    · simp [channels]
    · simpa [recoupling,channels] using congrArg (Nat.cast : ℕ → ℂ) (h (-a))
    · change ((entry a (-a) a a 0 0 : ℕ) : ℂ) = 1
      rw [h]; norm_num

theorem fusionCategory : IsFusionCategory ℂ Category := inferInstance

theorem category_table :
    categoryTable (C := Category) ℂ (GradedVec.simpleClassEquiv ℂ) = RankThree.pointedTable := by
  have h := recoupling_categoryTable recoupling (Equiv.refl (Fin 3))
  change categoryTable (C := Category) ℂ (GradedVec.simpleClassEquiv ℂ) = _ at h
  rw [h]
  funext i j k
  simp [channels, RankThree.pointedTable, FusionTable.ofAdd]

end
end CatLib.CyclicThree
