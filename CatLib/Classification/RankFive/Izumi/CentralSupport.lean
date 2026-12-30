/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:34:18 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.CentralRestrictions

/-! # Four distinguished constituents of the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi.Profile
open Row
open scoped Classical

variable {L : Type*} [Fintype L] (p : Profile L)

theorem exists_partner :
    ∃ u, light (p.row u) = 1 ∧ heavy (p.row u) = 2 ∧ weight (p.row u) = 1 ∧
      difference (p.row u) = 0 := by
  obtain ⟨a,m,w⟩ := p.unit_row
  obtain ⟨u,l,h,i,j⟩ := p.mate p.unit (by omega)
  refine ⟨u,by omega,by omega,by omega,j.trans ?_⟩
  unfold heavy at m
  unfold difference
  omega

/-- Image of the tensor unit under the nonidentity quadratic automorphism. -/
def partner : L := p.exists_partner.choose

theorem partner_row : light (p.row p.partner) = 1 ∧ heavy (p.row p.partner) = 2 ∧
    weight (p.row p.partner) = 1 ∧ difference (p.row p.partner) = 0 :=
  p.exists_partner.choose_spec

theorem unit_difference : difference (p.row p.unit) = 0 := by
  have h := p.unit_row.2.1
  unfold heavy at h
  unfold difference
  omega

/-- All other central labels. -/
def others : Finset L := ({p.unit, p.partner, p.plus, p.minus} : Finset L)ᶜ

theorem sum_others {R : Type*} [AddCommMonoid R] (f : L → R) :
    (∑ z ∈ p.others, f z) + (f p.unit + (f p.partner + (f p.plus + f p.minus))) =
      ∑ z, f z := by
  have a := p.unit_row.2.1
  have b := p.partner_row.2.1
  have c := p.plus_row.2.1
  have d := p.minus_row.2.1
  have e : p.plus ≠ p.minus := by
    intro eq
    have s := p.symmetry
    rw [← eq] at s
    exact delta_odd _ (by rw [c]) (by omega)
  have f₁ : p.unit ≠ p.partner := fun h => by rw [h,b] at a; contradiction
  have f₂ : p.unit ≠ p.plus := fun h => by rw [h,c] at a; contradiction
  have f₃ : p.unit ≠ p.minus := fun h => by rw [h,d] at a; contradiction
  have f₄ : p.partner ≠ p.plus := fun h => by rw [h,c] at b; contradiction
  have f₅ : p.partner ≠ p.minus := fun h => by rw [h,d] at b; contradiction
  rw [add_comm]
  convert Finset.sum_add_sum_compl ({p.unit, p.partner, p.plus, p.minus} : Finset L) f using 2
  · simp [e,f₁,f₂,f₃,f₄,f₅]
  · rfl

private theorem first (z : L) (h : weight (p.row z) = 1) :
    p.row z 0 = 1 ∧ p.row z 1 = 0 := by
  have b := p.cross z
  unfold weight at h
  by_cases t : p.row z 1 = 0
  · omega
  have := Nat.le_mul_of_pos_right (p.row z 0) (Nat.pos_of_ne_zero t)
  omega

private theorem pos_integral_part (z : L) (h : weight (p.row z) = 1) :
    1 + 2 * p.row z 2 = light (p.row z) := by
  rw [light, (p.first z h).1, (p.first z h).2, add_zero]

theorem norm_others : ∑ z ∈ p.others, weight (p.row z) ^ 2 = 4 := by
  have h := p.sum_others fun z => weight (p.row z) ^ 2
  rw [p.norm,p.unit_row.2.2,p.partner_row.2.2.1,p.plus_row.2.2,p.minus_row.2.2] at h
  omega

theorem orthogonal_others : ∑ z ∈ p.others,
    weight (p.row z) * difference (p.row z) = 0 := by
  have h := p.sum_others fun z => weight (p.row z) * difference (p.row z)
  rw [p.orthogonal,p.unit_row.2.2,p.partner_row.2.2.1,p.plus_row.2.2,p.minus_row.2.2,
    p.partner_row.2.2.2,p.unit_difference] at h
  simp only [one_mul,p.symmetry,add_zero] at h
  exact h

theorem doublet_others : ∑ z ∈ p.others, -weight (p.row z) * p.row z 2 = 2 := by
  have h := p.sum_others fun z => weight (p.row z) * p.row z 2
  obtain ⟨u,_,a⟩ := p.unit_row
  obtain ⟨v,_,b,_⟩ := p.partner_row
  obtain ⟨w,_,c⟩ := p.plus_row
  obtain ⟨x,_,d⟩ := p.minus_row
  rw [p.doublet,a,b,c,d] at h
  simp only [one_mul] at h
  simp only [neg_mul,Finset.sum_neg_distrib]
  have := p.pos_integral_part _ a
  have := p.pos_integral_part _ b
  have := p.pos_integral_part _ c
  have := p.pos_integral_part _ d
  omega

theorem nonpos {z : L} (hz : z ∈ p.others) : weight (p.row z) ≤ 0 := by
  have h := p.sum_others fun z => weight (p.row z) * p.row z 0
  obtain ⟨_,_,a⟩ := p.unit_row
  obtain ⟨_,_,b,_⟩ := p.partner_row
  obtain ⟨_,_,c⟩ := p.plus_row
  obtain ⟨_,_,d⟩ := p.minus_row
  rw [p.vacuum,a,b,c,d,(p.first _ a).1,(p.first _ b).1,(p.first _ c).1,(p.first _ d).1] at h
  have bound := Finset.single_le_sum (f := fun z => weight (p.row z) * p.row z 0)
    (s := p.others) (fun i _ => by
      rcases (p.row i 0).eq_zero_or_pos with r|r
      · simp [r]
      · exact mul_nonneg (weight_zero_of_pos _ (p.cross i) r) (by positivity)) hz
  by_contra! pos
  have n : 0 < p.row z 0 := by unfold weight at pos; omega
  have t := mul_pos pos (show (0 : ℤ) < p.row z 0 by exact_mod_cast n)
  norm_num at h
  omega

theorem negative_mem {z : L} (hz : weight (p.row z) < 0) : z ∈ p.others := by
  rw [others,Finset.mem_compl]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl|rfl|rfl)
  · rw [p.unit_row.2.2] at hz; omega
  · rw [p.partner_row.2.2.1] at hz; omega
  · rw [p.plus_row.2.2] at hz; omega
  · rw [p.minus_row.2.2] at hz; omega

end CatLib.RankFive.Izumi.Profile
