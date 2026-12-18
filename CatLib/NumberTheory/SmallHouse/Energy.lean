/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:56:09 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Cassels

/-! # Distances among the nonzero coefficients of a prime expansion -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {N p m : ℕ} {x w : ℂ} {a : Fin p → ℂ}
namespace Sample
variable (A : Sample N)

def energy (a : Fin p → ℂ) :=
  ∑ i ∈ supportOf a, ∑ j ∈ supportOf a, A.mass (a i - a j)

@[simp] theorem mass_neg (x : ℂ) : A.mass (-x) = A.mass x := by
  simp only [mass,map_neg,norm_neg]

theorem mass_sub_comm (x y : ℂ) : A.mass (x-y) = A.mass (y-x) := by
  rw [← A.mass_neg (x-y),neg_sub]

theorem distance_formula (hm : 0 < m) (hp : p.Prime) (hd : ¬p ∣ m) (dv : m*p ∣ N)
    (ha : ∀ i, a i ∈ R m) (hw : IsPrimitiveRoot w p) (e : x = eval w a) :
    2 * (p-1:ℝ) * A.mass x =
      2 * (p - ((supportOf a).card:ℝ)) * (∑ i ∈ supportOf a, A.mass (a i)) + A.energy a := by
  let s := supportOf a
  have z (i) (hi : i ∈ sᶜ) : a i = 0 := by simpa [s,supportOf] using hi
  have ct : (sᶜ.card : ℝ) = p - (s.card : ℝ) := by
    rw [card_compl,Nat.cast_sub (card_le_univ s),Fintype.card_fin]
  have zero : A.mass 0 = 0 := by simp [mass]
  have row (i) : ∑ j, A.mass (a i - a j) =
      (∑ j ∈ s, A.mass (a i - a j)) + (p - (s.card:ℝ))*A.mass (a i) := by
    rw [← sum_add_sum_compl s,sum_congr (s₁ := sᶜ) rfl (show ∀ j ∈ sᶜ,
      A.mass (a i - a j) = A.mass (a i) from fun j hj => by rw [z j hj,sub_zero]),
      sum_const,nsmul_eq_mul,ct]
  have outside (i) (hi : i ∈ sᶜ) : ∑ j, A.mass (a i - a j) = ∑ j ∈ s, A.mass (a j) := by
    rw [row,z i hi,zero,mul_zero,add_zero]
    simp only [zero_sub,mass_neg]
  rw [e,← A.fresh hm hp dv ha hd hw,← sum_add_sum_compl s,
    sum_congr (s₁ := sᶜ) rfl outside,sum_const,nsmul_eq_mul,ct]
  simp only [row,sum_add_distrib,← mul_sum,energy,s]
  ring

theorem energy_lower (ha : ∀ i, a i ∈ R N) (v : ℂ) :
    let t := (supportOf a).filter fun i => a i ≠ v
    2 * (t.card : ℝ) * ((supportOf a).card - (t.card:ℝ)) ≤ A.energy a := by
  intro t
  let s := supportOf a
  have sub : t ⊆ s := filter_subset _ _
  have row (i) (r : Finset (Fin p)) (h : r ⊆ s) (ne : ∀ j ∈ r, a j ≠ a i) :
      (r.card : ℝ) ≤ ∑ j ∈ s, A.mass (a i - a j) := by
    have le := sum_le_sum (s := r) (fun j hj => A.one_le_mass (sub_mem (ha i) (ha j))
      (sub_ne_zero.mpr (ne j hj).symm))
    simp only [sum_const,nsmul_eq_mul,mul_one] at le
    exact le.trans (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => A.mass_nonneg _)
  have e (i) (hi : i ∈ s \ t) : a i = v := by
    obtain ⟨h,g⟩ := mem_sdiff.mp hi
    by_contra ne
    exact g (mem_filter.mpr ⟨h,ne⟩)
  have l := sum_le_sum (s := t) fun i hi =>
    row i (s \ t) sdiff_subset (fun j hj => by rw [e j hj]; exact (mem_filter.mp hi).2.symm)
  have r := sum_le_sum (s := s \ t) fun i hi =>
    row i t sub (fun j hj => by rw [e i hi]; exact (mem_filter.mp hj).2)
  have both := add_le_add r l
  rw [sum_sdiff sub] at both
  have ct : ((s \ t).card : ℝ) = (s.card:ℝ) - t.card := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  simp only [sum_const,nsmul_eq_mul,ct] at both
  change 2 * (t.card:ℝ) * ((s.card:ℝ)-t.card) ≤ ∑ i ∈ s, ∑ j ∈ s, A.mass (a i - a j)
  linarith

theorem energy_gap (ha : ∀ i, a i ∈ R N) {i j : Fin p}
    (hi : i ∈ supportOf a) (hj : j ∈ supportOf a) (ne : a i ≠ a j) :
    2 * ((supportOf a).card - 1 : ℝ) ≤ A.energy a := by
  let t := (supportOf a).filter fun l => a l ≠ a j
  have pos : (1:ℝ) ≤ t.card := by
    exact_mod_cast (card_pos.mpr (show t.Nonempty from ⟨i,mem_filter.mpr ⟨hi,ne⟩⟩))
  have ub : (t.card:ℝ)+1 ≤ (supportOf a).card := by
    have lt : t.card < (supportOf a).card := card_lt_card
      ⟨filter_subset _ _,fun le => (mem_filter.mp (le hj)).2 rfl⟩
    exact_mod_cast lt
  have h : 2*(t.card:ℝ)*((supportOf a).card - (t.card:ℝ)) ≤ A.energy a := A.energy_lower ha (a j)
  nlinarith [mul_nonneg (sub_nonneg.mpr pos) (sub_nonneg.mpr ub)]

end Sample

end CatLib.CyclotomicMean
