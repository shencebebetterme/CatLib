/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:17:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketReferenceLoss

/-! # A simultaneous system for errors with all references -/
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

/-- Each residual must occur as the value of an exchanged deletion system. -/
def admissibleErrors (p q : S) : Submodule ℂ (W × W) :=
  ⨅ j ∈ active p q, (deletedValues p q (centered M j)).comap (rowError M j)

def compatibleRows (p q : S) (J : Finset S) :=
  rows M p q J ⊓ admissibleErrors M p q

theorem admissible_iff {z : W × W} : z ∈ admissibleErrors M p q ↔
    ∀ j ∈ active p q, rowError M j z ∈ deletedValues p q (centered M j) := by
  simp only [admissibleErrors,Submodule.mem_iInf,Submodule.mem_comap]

theorem single_admissible (i : S) : rows M p q {i} ≤ admissibleErrors M p q := by
  intro z hz
  apply (admissible_iff M).mpr
  intro j hj
  by_cases e : j = i
  · subst j
    rw [← error_image M hj]
    exact ⟨z,hz,rfl⟩
  have van : rowError M j z = 0 := sub_eq_zero.mpr (hz.2 j hj (by simpa using e))
  rw [van]; exact Submodule.zero_mem _

theorem admissible_empty : compatibleRows M p q ∅ = rows M p q ∅ := by
  apply inf_eq_left.mpr
  exact le_trans (b := rows M p q {p}) (fun _ h => ⟨h.1,fun j hj _ => h.2 j hj (by simp)⟩)
    (single_admissible M p)

theorem add_row_kernel (hi : i ∈ active p q) {J : Finset S} (out : i ∉ J) :
    rows M p q (insert i J) ⊓ LinearMap.ker (rowError M i) = rows M p q J := by
  ext z
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h.1,fun j hj miss => ?_⟩
    by_cases ne : j = i
    · subst j; exact sub_eq_zero.mp (show M i z.1 - z.1 - z.2 = 0 from e)
    exact h.2 j hj (by simp [ne,miss])
  intro h
  exact ⟨⟨h.1,fun j hj miss => h.2 j hj (fun t => miss (Finset.mem_insert_of_mem t))⟩,
    sub_eq_zero.mpr (h.2 i hi out)⟩

theorem admissible_step (hi : i ∈ active p q) {J : Finset S} (out : i ∉ J) :
    (compatibleRows M p q (insert i J)).map (rowError M i) =
        deletedValues p q (centered M i) ∧
    compatibleRows M p q (insert i J) ⊓ LinearMap.ker (rowError M i) =
        compatibleRows M p q J := by
  constructor
  · apply le_antisymm
    · rintro _ ⟨z,h,rfl⟩
      exact (admissible_iff M).mp h.2 i hi
    rw [← error_image M hi]
    apply Submodule.map_mono
    refine le_inf ?_ (single_admissible M i)
    exact fun _ h => ⟨h.1,fun j hj miss => h.2 j hj (fun t =>
      miss (Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp t))))⟩
  rw [compatibleRows,inf_right_comm,add_row_kernel M hi out,compatibleRows]

variable [FiniteDimensional ℂ W]

def shiftSum (p q : S) (J : Finset S) : ℕ :=
  ∑ j ∈ J, finrank ℂ (errorShift M p q j)

theorem compatible_dimension (J : Finset S) (sub : J ⊆ active p q) :
    finrank ℂ (compatibleRows M p q J) = finrank ℂ (rows M p q ∅) +
      J.card * loss M p q + shiftSum M p q J := by
  induction J using Finset.induction_on with
  | empty => rw [admissible_empty]; simp [shiftSum]
  | @insert i J out ih =>
    have hi := sub (Finset.mem_insert_self _ _)
    obtain ⟨im,ker⟩ := admissible_step M hi out
    rw [← dimension_map _ (rowError M i),im,ker,ih (fun _ h => sub (Finset.mem_insert_of_mem h))]
    have e := loss_eq (centered M i) (p := p) (q := q)
    rw [reference_loss M hi,centered_global M hi] at e
    unfold shiftSum
    rw [Finset.sum_insert out,Finset.card_insert_of_notMem out,Nat.succ_mul]
    omega


end CatLib.Frobenius.External.Chord.PacketTest
