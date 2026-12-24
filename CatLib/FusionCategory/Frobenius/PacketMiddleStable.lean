/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:03:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSplitImages

/-! # Stability of the common image far from the endpoints -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}

def motionRange (M : S → End ℂ W) (j : S) := LinearMap.range (M j - 1)

def commonOn (M : S → End ℂ W) (J : Finset S) : Submodule ℂ W :=
  ⨅ j ∈ J, motionRange M j

theorem intersection_le_row {j : S} (hj : j ∈ active p q) :
    intersection p q M ≤ motionRange M j := by
  simp only [active,Finset.mem_erase] at hj
  exact iInf_le_of_le j (iInf_le_of_le hj.2.1 (iInf_le_of_le hj.1 le_rfl))

theorem interval_common {A J : Finset S} (card : 2 ≤ A.card) :
    intervalValues M A J ≤ commonOn M J :=
  le_iInf fun _ => le_iInf fun hj => interval_range card hj

variable [FiniteDimensional ℂ W]

def imageExcess (M : S → End ℂ W) (A : Finset S) (d : ℕ) :=
  (∑ j ∈ A, finrank ℂ (motionRange M j)) - (finrank ℂ W + (A.card - 1) * d)

theorem commonOn_eq {d : ℕ} (top : total p q M = ⊤) (lower : d ≤ finrank ℂ (intersection p q M))
    {J : Finset S} (sub : J ⊆ active p q)
    (many : imageExcess M (active p q) d < J.card - 1) :
    commonOn M J = intersection p q M ∧ finrank ℂ (intersection p q M) = d := by
  have ne := Finset.card_pos.mp (show 0 < J.card by omega)
  have le : intersection p q M ≤ commonOn M J :=
    le_iInf fun j => le_iInf fun hj => intersection_le_row (sub hj)
  have h : finrank ℂ (commonOn M J) ≤ d := by
    refine partial_intersection_bound sub ne (motionRange M) (intersection p q M) _
      (fun _ hj => intersection_le_row hj) ?_ top lower ?_
    · exact fun j hj => iInf_le_of_le j (iInf_le_of_le hj le_rfl)
    unfold imageExcess at many
    omega
  exact ⟨(Submodule.eq_of_le_of_finrank_le le (h.trans lower)).symm,
    Nat.le_antisymm ((Submodule.finrank_mono le).trans h) lower⟩

/-- A pivot with sufficiently many marks on each side preserves the entire
common image. The threshold uses only the ranks of the original matrices. -/
theorem middle_stable {d : ℕ} (card : 2 ≤ (active p q).card)
    (top : total p q M = ⊤) (lower : d ≤ finrank ℂ (intersection p q M))
    (j : S) (left : imageExcess M (active p q) d < ((active p q).filter (· ≤ j)).card - 1)
    (right : imageExcess M (active p q) d < ((active p q).filter (j ≤ ·)).card - 1)
    (enough : d ≤ finrank ℂ (chainValues M (active p q) (active p q) [j])) :
    (intersection p q M).map (M j) = intersection p q M := by
  obtain ⟨l,eq⟩ := commonOn_eq top lower (Finset.filter_subset _ _) left
  obtain ⟨r,_⟩ := commonOn_eq top lower (Finset.filter_subset _ _) right
  let I := intersection p q M
  let X := chainValues M (active p q) (active p q) [j]
  have le : X ≤ I ⊓ I.map (M j) := by
    unfold X
    rw [chainValues,chainValues]
    exact inf_le_inf ((interval_common card).trans l.le)
      (Submodule.map_mono ((interval_common card).trans r.le))
  have sub : I ≤ I.map (M j) := by
    have e := Submodule.eq_of_le_of_finrank_le (le.trans inf_le_left) (eq.le.trans enough)
    exact e.ge.trans (le.trans inf_le_right)
  exact (Submodule.eq_of_le_of_finrank_le sub (Submodule.finrank_map_le _ _)).symm

end CatLib.Frobenius.External.Chord.PacketTest
