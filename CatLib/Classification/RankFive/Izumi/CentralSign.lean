/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:36:36 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.CentralParity
public import CatLib.Classification.RankFive.Izumi.CentralExcess

/-! # A central sign line forced by an integral fusion coefficient

The unit and its partner contribute `(D+D')/64 = 3/2` to the coefficient
of the first codegree-four label in the product of the two such labels.
Without a central lift of the involution, the remaining terms have total
absolute value strictly less than one half.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi.Profile
open Row
open scoped Classical

variable {L : Type*} [Fintype L] (p : Profile L)

private def rest : Finset L := (Finset.univ.erase p.unit).erase p.partner

private theorem sum_rest {R : Type*} [AddCommMonoid R] (f : L → R) :
    (∑ z ∈ p.rest, f z) + f p.partner + f p.unit = ∑ z, f z := by
  have ne : p.partner ≠ p.unit := by
    intro e
    have h := p.partner_row.2.1
    rw [e,p.unit_row.2.1] at h
    contradiction
  rw [rest, Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩),
    Finset.sum_erase_add _ _ (Finset.mem_univ _)]

private theorem sum_excess : ∑ z ∈ p.rest, excess (p.row z) = 2 := by
  have s := p.sum_rest fun z => excess (p.row z)
  simp only [excess,Finset.sum_sub_distrib,p.unit_difference,p.unit_row.2.2,p.partner_row.2.2.1,
    p.partner_row.2.2.2,p.norm,p.norm'] at s ⊢
  norm_num at s
  omega

private theorem sign_excess (r : Row) (w : weight r ^ 2 = 1) (h : heavy r % 2 = 1) :
    0 ≤ excess r := by
  unfold excess
  rw [w]
  have t := delta_odd r h
  rcases t.lt_or_gt with t|t <;> nlinarith

private theorem excess_nonneg (no : ∀ z, ¬ (p.row z).IsSign) (z : L) (hz : z ∈ p.rest) :
    0 ≤ excess (p.row z) ∧ (weight (p.row z) = 0 ∨ weight (p.row z) ^ 2 = 1) := by
  by_cases h : z ∈ p.others
  · rcases (p.nonpos h).eq_or_lt with w|w
    · exact ⟨by rw [excess,w]; simpa using sq_nonneg (difference (p.row z)), Or.inl w⟩
    have q : weight (p.row z) ^ 2 = 1 := by rw [p.weight_of_negative w]; norm_num
    exact ⟨sign_excess _ q (p.odd_above no w),Or.inr q⟩
  simp only [rest,Finset.mem_erase] at hz
  simp only [others,Finset.mem_compl,not_not,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|rfl|rfl
  · exact (hz.2.1 h).elim
  · exact (hz.1 h).elim
  · have q : weight (p.row p.plus) ^ 2 = 1 := by rw [p.plus_row.2.2]; norm_num
    exact ⟨sign_excess _ q (by rw [p.plus_row.2.1]),Or.inr q⟩
  · have q : weight (p.row p.minus) ^ 2 = 1 := by rw [p.minus_row.2.2]; norm_num
    exact ⟨sign_excess _ q (by rw [p.minus_row.2.1]),Or.inr q⟩

private theorem cubic_pair : cubic (p.row p.partner) + cubic (p.row p.unit) = 3 / 2 := by
  obtain ⟨a,b,c⟩ := p.unit_row
  obtain ⟨d,e,f,g⟩ := p.partner_row
  unfold cubic left right size mass
  rw [a,b,c,d,e,f,g,p.unit_difference]
  push_cast
  have pos : 0 < 1 + 2 * heavyDim := by linarith [heavyDim_gt]
  field_simp [pos.ne']
  field_simp [show 1 + heavyDim * 2 ≠ 0 by linarith]
  nlinarith [heavyDim_sq]

/-- The restriction matrix has a row consisting precisely of the involution. -/
theorem exists_sign : ∃ z, (p.row z).IsSign := by
  by_contra! no
  have lo (z : L) (hz : z ∈ p.rest) := (p.excess_nonneg no z hz).1
  have bound (z : L) (hz : z ∈ p.rest) : |cubic (p.row z)| ≤ 15 / 64 * (excess (p.row z) : ℝ) :=
    cubic_bound _ (lo z hz) ((Finset.single_le_sum lo hz).trans p.sum_excess.le)
      (p.excess_nonneg no z hz).2
  have s := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum bound)
  rw [← Finset.mul_sum, ← Int.cast_sum,p.sum_excess,abs_le] at s
  obtain ⟨n,hn⟩ := p.verlinde
  rw [← p.sum_rest,add_assoc,p.cubic_pair] at hn
  norm_num at s
  have a : 1 < (n : ℝ) := by linarith
  have b : (n : ℝ) < 2 := by linarith
  norm_cast at a b
  omega

end CatLib.RankFive.Izumi.Profile
