/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:35:58 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.CentralSupport
public import CatLib.Classification.RankFive.Izumi.CentralSizes

/-! # Odd heavy multiplicities above the involution -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi.Profile
open Row
open scoped Classical

variable {L : Type*} [Fintype L] (p : Profile L)

omit [Fintype L] in
/-- Equality in a positive moment leaves no other support. -/
private theorem only_term (s : Finset L) (f : L → ℤ) (hf : ∀ i ∈ s, 0 ≤ f i)
    {z : L} (hz : z ∈ s) (sum : ∑ i ∈ s, f i = f z) {t : L} (ht : t ∈ s) (ne : t ≠ z) :
    f t = 0 := by
  have x : ∑ i ∈ s.erase z, f i = 0 := by
    have := s.sum_erase_add f hz
    omega
  have y := Finset.single_le_sum (s := s.erase z) (f := f)
    (fun i hi => hf i (Finset.mem_of_mem_erase hi)) (Finset.mem_erase.mpr ⟨ne,ht⟩)
  exact (y.trans x.le).antisymm (hf _ ht)

private theorem neg_bounds {z : L} (h : weight (p.row z) < 0) :
    p.row z 0 = 0 ∧ (weight (p.row z) = -1 ∨ weight (p.row z) = -2) ∧
    -weight (p.row z) * p.row z 2 ≤ (2 : ℤ) := by
  have hz := p.negative_mem h
  have a := Finset.single_le_sum (f := fun t => weight (p.row t) ^ 2)
    (s := p.others) (fun i _ => sq_nonneg _) hz
  have b := Finset.single_le_sum (f := fun t => -weight (p.row t) * p.row t 2)
    (s := p.others) (fun i hi => mul_nonneg (neg_nonneg.mpr (p.nonpos hi)) (by positivity)) hz
  rw [p.norm_others] at a
  rw [p.doublet_others] at b
  refine ⟨Nat.eq_zero_of_not_pos (fun pos => h.not_ge (weight_zero_of_pos _ (p.cross z) pos)),?_,b⟩
  have : -2 ≤ weight (p.row z) := by nlinarith
  omega

theorem weight_of_negative {z : L} (h : weight (p.row z) < 0) : weight (p.row z) = -1 := by
  obtain ⟨vac,w,_⟩ := p.neg_bounds h
  rcases w with w|w
  · exact w
  exfalso
  have hz := p.negative_mem h
  have only (t : L) (ht : t ∈ p.others) (n : t ≠ z) : weight (p.row t) = 0 := by
    have a := only_term p.others (fun i => weight (p.row i) ^ 2) (fun _ _ => sq_nonneg _)
      hz (by rw [p.norm_others,w]; norm_num) ht n
    exact eq_zero_of_pow_eq_zero a
  have b := p.doublet_others
  have c := p.orthogonal_others
  rw [Finset.sum_eq_single_of_mem z hz (fun t ht ne => by rw [only _ ht ne]; simp), w] at b
  rw [Finset.sum_eq_single_of_mem z hz (fun t ht ne => by rw [only _ ht ne]; simp), w] at c
  have a : light (p.row z) = 4 := by unfold light; unfold weight at w; omega
  obtain ⟨t,_,m,v,_⟩ := p.mate z (by omega)
  have eq : t = z := by
    by_contra ne
    have := only t (p.negative_mem (by omega)) ne
    omega
  subst t
  exact p.not_doubled z w (by omega) a (by omega)

private theorem light_bound {z : L} (h : weight (p.row z) = -1) :
    light (p.row z) = 1 ∨ light (p.row z) = 3 := by
  have neg : weight (p.row z) < 0 := by omega
  obtain ⟨vac,_,b⟩ := p.neg_bounds neg
  rw [h,neg_neg,one_mul] at b
  have a : light (p.row z) = 1 + 2 * p.row z 2 := by unfold light; unfold weight at h; omega
  by_contra! ne
  have e : light (p.row z) = 5 := by omega
  obtain ⟨t,l,m,v,_⟩ := p.mate z (by omega)
  have eq : t = z := by
    by_contra n
    have ht : weight (p.row t) < 0 := by omega
    have c := (p.neg_bounds ht).1
    have u := only_term p.others (fun i => -weight (p.row i) * p.row i 2)
      (fun i hi => mul_nonneg (neg_nonneg.mpr (p.nonpos hi)) (by positivity))
      (p.negative_mem neg) (by rw [p.doublet_others,h,neg_neg,one_mul]; omega)
      (p.negative_mem ht) n
    rw [v,h,neg_neg,one_mul] at u
    unfold light at l e
    unfold weight at v h
    omega
  subst t
  exact p.not_five z h e (by omega)

private theorem heavy_pos (no : ∀ z, ¬ (p.row z).IsSign) {z : L}
    (h : weight (p.row z) = -1) : 0 < heavy (p.row z) := by
  have vac := (p.neg_bounds (z := z) (by omega)).1
  have l := p.light_bound h
  unfold light at l
  unfold weight at h
  by_cases e : p.row z 2 = 1
  · exact p.no_small z vac (by omega) e
  by_contra! n
  unfold heavy at n
  exact no z ⟨vac,by omega,by omega,by omega,by omega⟩

theorem odd_above (no : ∀ z, ¬ (p.row z).IsSign) {z : L} (h : weight (p.row z) < 0) :
    heavy (p.row z) % 2 = 1 := by
  have w := p.weight_of_negative h
  obtain ⟨t,a,b,c,_⟩ := p.mate z (by rcases p.light_bound w with a|a <;> omega)
  have v := c.trans w
  have j := p.heavy_pos no w
  have k := p.heavy_pos no v
  rcases p.light_bound w with e|e
  · omega
  by_contra n
  have d : heavy (p.row z) = 2 ∨ heavy (p.row z) = 4 := by omega
  rcases d with d|d
  · exact p.not_even_pair z t w v e (by omega) d (by omega)
  · exact p.not_even_pair t z v w (by omega) e (by omega) d

end CatLib.RankFive.Izumi.Profile
