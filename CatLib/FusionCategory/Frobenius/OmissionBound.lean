/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:24:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OmissionMass

/-! # The rank cost of an undetected boundary space -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.Defect
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)

variable (nonzero : invisible B ≠ ⊥)
include ok size hr irr nonzero

/-- Every omitted mark contributes the whole invisible space and all
the freedom in its local primitive. One copy of the invisible space
is used to choose the reference primitive. -/
theorem omission_bound {p q : S} (gap : Gap p q) (A : Finset S) (hp : p ∉ A) (hq : q ∉ A) :
    (∑ i ∈ A, finrank ℂ (fixed B i i)) + (A.card - 1) * finrank ℂ (invisible B) ≤
      finrank ℂ (directions B {j | j ∉ A}) := by
  let := finite B ok size hr irr
  obtain ⟨s⟩ := hasSection B
  rcases A.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  have le := s.sum_bound ok size hr irr nonzero gap A hp hq
  rw [s.count ok size (i := i) (R := {j | j ∉ A}) (fun h => h hi)] at le
  have a : A.card = A.card - 1 + 1 := by have := Finset.card_pos.mpr ⟨i,hi⟩; omega
  have mul := congrArg (· * finrank ℂ (invisible B)) a
  rw [Nat.succ_mul] at mul
  omega

def EnoughFixed : Prop :=
  ∀ (p q : S), Gap p q → ∀ A : Finset S, p ∉ A → q ∉ A →
    (∑ i ∈ A, finrank ℂ (fixed B i i)) + (A.card - 1) ≤
      finrank ℂ (directions B {j | j ∉ A})

theorem enough_fixed : EnoughFixed B := by
  let := finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr nonzero
  intro p q g A hp hq
  have low := Nat.le_mul_of_pos_right (A.card - 1) pos
  exact le_trans (Nat.add_le_add_left low _) (omission_bound B ok size hr irr nonzero g A hp hq)

end CatLib.Frobenius.External.Chord.Defect
