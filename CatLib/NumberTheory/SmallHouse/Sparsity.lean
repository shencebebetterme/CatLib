/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:46:42 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Trace
public import CatLib.NumberTheory.CyclotomicExpansion

/-! # Counting unequal coefficients in a prime layer -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {m p : ℕ} {a : Fin p → ℂ} {w x : ℂ}

def supportOf (a : Fin p → ℂ) := univ.filter fun i => a i ≠ 0

namespace Sample

theorem count (A : Sample m) (ha : ∀ i, a i ∈ R m) :
    ((supportOf a).card : ℝ) ≤ ∑ i, A.mass (a i) := by
  have le := sum_le_sum (s := supportOf a) (fun i hi =>
    A.one_le_mass (ha i) (mem_filter.mp hi).2)
  simp only [sum_const,nsmul_eq_mul,mul_one] at le
  exact le.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => A.mass_nonneg _)

theorem count_diff (A : Sample m) (ha : ∀ i, a i ∈ R m) (v : ℂ) :
    let t := univ.filter fun i => a i ≠ v
    2 * (t.card:ℝ) * ((p:ℝ) - t.card) ≤ ∑ i, ∑ j, A.mass (a i - a j) := by
  intro t
  have row (i) (s : Finset (Fin p)) (ne : ∀ j ∈ s, a j ≠ a i) :
      (s.card : ℝ) ≤ ∑ j, A.mass (a i - a j) := by
    have le := sum_le_sum (s := s) (fun j hj => A.one_le_mass (sub_mem (ha i) (ha j))
      (sub_ne_zero.mpr (ne j hj).symm))
    simp only [sum_const,nsmul_eq_mul,mul_one] at le
    exact le.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => A.mass_nonneg _)
  have e (i) (hi : i ∈ tᶜ) : a i = v := by simpa [t] using hi
  have l := sum_le_sum (s := t) fun i hi =>
    row i tᶜ (fun j hj => by rw [e j hj]; exact (mem_filter.mp hi).2.symm)
  have r := sum_le_sum (s := tᶜ) fun i hi =>
    row i t (fun j hj => by rw [e i hi]; exact (mem_filter.mp hj).2)
  have both := add_le_add l r
  rw [sum_add_sum_compl] at both
  have ct : (tᶜ.card : ℝ) = p - (t.card : ℝ) := by
    rw [card_compl,Nat.cast_sub (card_le_univ t),Fintype.card_fin]
  simp only [sum_const,nsmul_eq_mul,ct] at both
  linarith

variable {N : ℕ}

/-- Center a fresh prime expansion at a coefficient whose row of differences
has cost at most the average. -/
theorem center (A : Sample N) (hm : 0 < m) (hp : p.Prime) (hd : ¬ p ∣ m)
    (dv : m*p ∣ N) (hx : x ∈ R (m*p)) :
    ∃ (w : ℂ) (b : Fin p → ℂ), IsPrimitiveRoot w p ∧ (∀ i, b i ∈ R m) ∧
      x = eval w b ∧ (p:ℝ) * (∑ i, A.mass (b i)) ≤ 2*(p-1:ℝ)*A.mass x ∧
      ((supportOf b).card : ℝ) * ((p:ℝ) - (supportOf b).card) ≤ (p-1:ℝ)*A.mass x := by
  obtain ⟨w,hw⟩ := primitive hp.ne_zero
  obtain ⟨f,hf,e⟩ := expand hm hp.pos (hw.pow_of_coprime m
    (hp.coprime_iff_not_dvd.mpr hd).symm) hx
  have me (i) := ring_mono ((dvd_mul_right m p).trans dv) (hf i)
  have cost := A.fresh hm hp dv hf hd hw
  rw [← e] at cost
  let : NeZero p := ⟨hp.ne_zero⟩
  have pp : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨j,_,small⟩ := exists_le_of_sum_le (univ_nonempty (α := Fin p))
    (f := fun i => ∑ j, A.mass (f i - f j)) (g := fun _ => 2*(p-1:ℝ)*A.mass x / p)
    (by rw [cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ pp.ne'])
  let b (i) := f i - f j
  have mb (i) : b i ∈ R m := sub_mem (hf i) (hf j)
  refine ⟨w,b,hw,mb,?_,?_,?_⟩
  · have z : ∑ i : Fin p, w ^ i.val = 0 := by
      rw [← sum_range (fun i => w ^ i)]
      apply mul_right_cancel₀ (sub_ne_zero.mpr (hw.ne_one hp.one_lt))
      rw [geom_sum_mul,hw.pow_eq_one,sub_self,zero_mul]
    rw [e,eval,eval]
    simp only [b,mul_sub,sum_sub_distrib,← sum_mul,z,zero_mul,sub_zero]
  · have q : ∑ i, A.mass (b i) = ∑ i, A.mass (f j - f i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show b i = -(f j - f i) by dsimp [b]; ring]
      simp only [Sample.mass,map_neg,norm_neg]
    rw [q,mul_comm]
    exact (le_div_iff₀ pp).mp small
  · have q := A.count_diff me (f j)
    rw [cost] at q
    have t : supportOf b = univ.filter fun i => f i ≠ f j := by
      simp [supportOf,b,sub_ne_zero]
    rw [t]
    dsimp only at q
    linarith

/-- A coefficient repeated at least p-7 times. The second inequality gives
a useful smaller support even before exploiting reality. -/
theorem few (A : Sample (m*p)) (hm : 0 < m) (hp : p.Prime) (hd : ¬ p ∣ m)
    (hx : x ∈ R (m*p)) (mass : A.mass x < 23/6) :
    ∃ (w : ℂ) (b : Fin p → ℂ), IsPrimitiveRoot w p ∧ (∀ i, b i ∈ R m) ∧
      x = eval w b ∧ (supportOf b).card ≤ 7 ∧
      ((supportOf b).card : ℝ) * ((p:ℝ) - (supportOf b).card) < (p-1:ℝ)*(23/6) := by
  obtain ⟨w,b,hw,mb,e,l,r⟩ := A.center hm hp hd dvd_rfl hx
  have pp : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have lt := mul_lt_mul_of_pos_left mass (by linarith : 0 < (p:ℝ)-1)
  refine ⟨w,b,hw,mb,e,?_,by linarith⟩
  have le := A.count (fun i => ring_mono (dvd_mul_right m p) (mb i))
  by_contra! big
  have bnd : (8:ℝ) ≤ (supportOf b).card := by exact_mod_cast big
  linarith [mul_le_mul_of_nonneg_left (bnd.trans le) (by positivity : (0:ℝ) ≤ p)]

end Sample
end CatLib.CyclotomicMean
