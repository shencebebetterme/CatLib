/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:28:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPairedComparison

/-! # Necessary inequalities for a specified number of independent errors -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {S : Finset ℕ} {p q i : S}
    {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W)
local notation "A" => active p q
local notation "Z" => deletedValues p q M
local notation "C" => testValues M (active p q)
local notation "N" => centered M i

variable [FiniteDimensional ℂ W]

structure PairedBounds (p q : S) (t : ℕ) : Prop where
  transport : ∀ i ∈ active p q, t ≤ freedom M p q i
  supported : ∀ J ⊆ active p q, J.Nonempty →
    (J.card - 1) * t + shiftSum M p q J + finrank ℂ (rowFixed M (active p q)) ≤
      finrank ℂ ↥(rowFixed M (active p q \ J) ⊓ centeredPreimage M p q)
  common : let m := (active p q).card
    m * (m - 2) * t + m * finrank ℂ (rowFixed M (active p q)) +
      (m - 1) * (finrank ℂ (intersection p q M) + shiftSum M p q (active p q)) ≤
        (m - 1) * finrank ℂ W

structure FirstBounds (p q : S) (t : ℕ) : Prop where
  deleted : t ≤ loss M p q
  pairs : (active p q).card * t + adjustmentCount M p q ≤
    finrank ℂ (pairSpace M p q) + finrank ℂ (commonRanges M p q)
  adjusted : let m := (active p q).card
    (m * (m - 1) - 1) * t + (m - 1) * adjustmentCount M p q ≤ (m - 1) * finrank ℂ W
  excess : ∀ i ∈ active p q, let m := (active p q).card
    m * (m - 2) * freedom M p q i + m * finrank ℂ (rowFixed M (active p q)) +
      (m - 1) * (t + adjustmentCount M p q) ≤ (m - 1) * finrank ℂ W
  differences : ∀ i ∈ active p q, ∀ j ∈ active p q, j ≠ i →
    ((active p q).card - 2) * t + finrank ℂ (testValues M (active p q)) +
      shiftSum M p q (((active p q).erase j).erase i) +
      finrank ℂ (LinearMap.range (M i - M j)) ≤ finrank ℂ W

theorem paired_bounds {t : ℕ} (size : 3 ≤ (active p q).card)
    (top : total p q M = ⊤) (le : ∀ i ∈ active p q, t ≤ freedom M p q i) :
    PairedBounds M p q t := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (active p q).card by omega)
  have step (k a b : ℕ) : k * t + a + b ≤ k * freedom M p q i + a + b :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le i hi)) _) _
  exact ⟨le,fun J sub ne => (step _ _ _).trans (paired_upper M size hi J sub ne),
    (step _ _ _).trans (paired_combined M size top hi)⟩

theorem first_bounds {t : ℕ} (size : 3 ≤ (active p q).card)
    (top : total p q M = ⊤) (le : t ≤ loss M p q) : FirstBounds M p q t := by
  have step (k a : ℕ) : k * t + a ≤ k * loss M p q + a :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _
  constructor
  · exact le
  · exact (step _ _).trans (pair_bound M size)
  · exact (step _ _).trans (adjusted_bound M size top)
  · intro i hi m
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)) _).trans
      (paired_adjusted M size top hi)
  intro i hi j hj ne
  exact (Nat.add_le_add_right (Nat.add_le_add_right (step _ _) _) _).trans
    (relative_rank M size hi hj ne)


end CatLib.Frobenius.External.Chord.PacketTest
