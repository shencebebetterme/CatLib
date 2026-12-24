/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:04:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMiddleStable

/-! # Localization of the failure of invariance to the ends of a packet -/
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

def nearEnd (A : Finset S) (e : ℕ) (j : S) : Prop :=
  (A.filter (· ≤ j)).card ≤ e + 1 ∨ (A.filter (j ≤ ·)).card ≤ e + 1

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (qc : Gap q c) (first : ∀ z : S, p ≤ z)
    (U : Subrepresentation (part B (packet (n := n) r p q))) (ne : U ≠ ⊥)
local notation "A" => active p q
local notation "F" => matrices B p q U
local notation "I" => intersection p q (matrices B p q U)
local notation "d₀" => finrank ℂ (intertwining B p q (matrices B p q U))
include w pq qc first ne

theorem escape_near_end :
    ∃ j ∈ active p q, nearEnd A (imageExcess F A d₀) j ∧
      ∃ v ∈ I, F j v ∉ I := by
  have sz : 3 ≤ (active p q).card := by rw [active_card pq.lt.ne]; have := w.size; omega
  have low := common_bound w pq qc first F
  have pos := (multiplicity_pos w (.inl pq) U ne).trans_le low
  by_contra! h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (active p q).card by omega)
  have zero : I = ⊥ := by
    refine stable_inside w pq U I ?_ hi (intersection_le_row hi)
    intro j hj v hv
    by_cases outer : nearEnd A (imageExcess F A d₀) j
    · exact h j hj outer v hv
    simp only [nearEnd,not_or,not_le] at outer
    have enough := chain_tests w p q c pq qc first _ F [j]
      (by simpa using active_after pq first hj) (by simp)
    have e := middle_stable (by omega) (sum_top w pq U) low j
      (by omega) (by omega) enough
    exact e.le (show F j v ∈ (I).map (F j) from ⟨v,hv,rfl⟩)
  rw [zero,finrank_bot] at pos
  exact pos.false

theorem minimal_excess (small : finrank ℂ U.toSubmodule ≤ S.card - 2) :
    imageExcess F A d₀ ≤ 1 := by
  have pos := multiplicity_pos w (.inl pq) U ne
  have card := active_card pq.lt.ne
  have dim := first_bound w pq qc first U ne
  have rank (j : S) (hj : j ∈ active p q) : finrank ℂ (motionRange F j) ≤ 2 := by
    simp only [active,Finset.mem_erase] at hj
    have bound := (motion_bounds w (.inl pq) F hj.2.1 hj.1).2
    have low := Nat.le_mul_of_pos_right (S.card - 4) pos
    unfold motionRange
    omega
  have sum := Finset.sum_le_sum rank
  rw [Finset.sum_const,smul_eq_mul] at sum
  have low := Nat.le_mul_of_pos_right ((active p q).card - 1) pos
  unfold imageExcess
  omega

theorem minimal_line (small : finrank ℂ U.toSubmodule ≤ S.card - 2) :
    finrank ℂ I = 1 ∧ d₀ = 1 := by
  have ex := minimal_excess w pq qc first U ne small
  have card : 3 ≤ (active p q).card := by rw [active_card pq.lt.ne]; have := w.size; omega
  have low := common_bound w pq qc first F
  have eq := (commonOn_eq (sum_top w pq U) low (Finset.Subset.refl _) (by omega)).2
  have pos := multiplicity_pos w (.inl pq) U ne
  have h := strict w pq qc first F pos
  have one : d₀ = 1 := by
    by_contra bad
    have more := Nat.mul_le_mul_left (S.card - 3) (show 2 ≤ d₀ by omega)
    have := w.size
    omega
  exact ⟨eq.trans one,one⟩

end CatLib.Frobenius.External.Chord.PacketTest
