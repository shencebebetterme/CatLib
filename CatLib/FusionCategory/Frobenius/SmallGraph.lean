/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 12:53:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndexSpectrum

/-! # Signed incidence matrices below norm two

Orient each edge towards the endpoint of greater Perron weight. Below two,
at most one other edge can meet the smaller endpoint. This gives the arm
recurrence without an ADE classification or a choice of signs on a tree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.SmallGraph
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {I : Type*} [Fintype I] (m : I → I → ℕ) (s : I → I → ℤ)
    (sym : ∀ i j, m i j = m j i) (sgn : ∀ i j, s i j = s j i)
    (bd : ∀ i j, (s i j).natAbs ≤ m i j)
    (par : ∀ i j, m i j = 1 → (s i j).natAbs = 1)
    {r : ℝ} (d : I → ℝ) (pos : ∀ i, 0 < d i)
    (fp : ∀ i, ∑ j, (m i j : ℝ) * d j = r * d i)

include pos fp in
theorem edge_le (i j : I) : (m i j : ℝ) * d j ≤ r * d i := by
  rw [← fp]
  exact single_le_sum (f := fun k => (m i k : ℝ) * d k)
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pos k).le) (mem_univ _)

include pos fp sym in
theorem simple (small : r < 2) (i j : I) : m i j ≤ 1 := by
  by_contra! h
  have e := edge_le m d pos fp i j
  have f := edge_le m d pos fp j i
  rw [sym j i] at f
  have h' : (2 : ℝ) ≤ m i j := by exact_mod_cast h
  nlinarith [pos i,pos j]

include sym pos fp in
theorem arm (small : r < 2) (i j : I) (e : m i j = 1) (le : d i ≤ d j) :
    ∀ k ∈ univ.erase j, m i k ≠ 0 →
      d k < d i ∧ ∀ l ∈ univ.erase j, l ≠ k → m i l = 0 := by
  have h := fp i
  rw [← sum_erase_add _ _ (mem_univ j), e,Nat.cast_one, one_mul] at h
  have hs : ∑ k ∈ univ.erase j, (m i k : ℝ) * d k < d i := by
    nlinarith [pos i]
  have lower (k) (hk : m i k ≠ 0) : d i < 2 * ((m i k : ℝ) * d k) := by
    have a := edge_le m d pos fp k i
    have ek : m i k = 1 := by
      have := simple m sym d pos fp small i k
      omega
    rw [sym k i,ek,Nat.cast_one,one_mul] at a
    rw [ek,Nat.cast_one,one_mul]
    nlinarith [pos k]
  intro k hk ne
  have f (l) (_ : l ∈ univ.erase j) : 0 ≤ (m i l : ℝ) * d l :=
    mul_nonneg (Nat.cast_nonneg _) (pos l).le
  constructor
  · have a := (single_le_sum f hk).trans_lt hs
    have := simple m sym d pos fp small i k
    rwa [show m i k = 1 by omega,Nat.cast_one,one_mul] at a
  intro l hl lk
  by_contra hn
  rw [← sum_erase_add _ _ hk] at hs
  have a := single_le_sum (f := fun t => (m i t : ℝ) * d t)
    (fun t ht => f t (mem_of_mem_erase ht)) (mem_erase.mpr ⟨lk,hl⟩)
  linarith [lower k ne,lower l hn]

def wave (n k : ℕ) : ℝ := Real.sin (k * (Real.pi / n))

theorem wave_pos {k n : ℕ} (hk : 0 < k) (lt : k < n) : 0 < wave n k := by
  have nn : (0 : ℝ) < n := by exact_mod_cast (hk.trans lt)
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ nn,mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast lt) Real.pi_pos

theorem wave_rec (n k : ℕ) :
    wave n (k+2) = 2 * Real.cos (Real.pi / n) * wave n (k+1) - wave n k := by
  let t := Real.pi / n
  change Real.sin (_ * t) = 2 * Real.cos t * Real.sin (_ * t) - Real.sin (k * t)
  have h := Real.sin_sub ((k+1 : ℝ) * t) t
  rw [show (k+1 : ℝ) * t - t = k * t by ring] at h
  push_cast
  rw [show (k+2 : ℝ) * t = (k+1 : ℝ) * t + t by ring,Real.sin_add,h]
  ring

variable (n : ℕ) (hn : 3 ≤ n) (x : I → ℂ) (nz : ∀ i, x i ≠ 0)
    (ev : ∀ i, ∑ j, (s i j : ℂ) * x j = (↑(2 * Real.cos (Real.pi / n) : ℝ) : ℂ) * x i)

include sym sgn bd par pos fp hn nz ev in
theorem propagate (small : r < 2) (i j : I) (e : m i j = 1) (le : d i ≤ d j) :
    ∃ k : ℕ, k+2 < n ∧ (s i j : ℂ) * x j * wave n (k+1) = x i * wave n (k+2) := by
  have wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) d)
  induction i using wf.induction generalizing j with
  | h i ih =>
    have h := ev i
    rw [← sum_erase_add _ _ (mem_univ j)] at h
    have z (k) (hk : m i k = 0) : (s i k : ℂ) * x k = 0 := by
      have := bd i k
      simp [show s i k = 0 by omega]
    by_cases all : ∀ k ∈ univ.erase j, m i k = 0
    · rw [sum_eq_zero (fun k hk => z k (all k hk)),zero_add] at h
      refine ⟨0,hn,?_⟩
      rw [wave_rec,h,show wave n 0 = 0 by simp [wave]]
      push_cast
      ring
    push Not at all
    obtain ⟨l,hl,ne⟩ := all
    obtain ⟨lt,unique⟩ := arm m sym d pos fp small i j e le l hl ne
    rw [sum_eq_single_of_mem l hl (fun b hb hbl => z b (unique b hb hbl))] at h
    have el : m i l = 1 := by have := simple m sym d pos fp small i l; omega
    obtain ⟨k,hk,a⟩ := ih l lt i ((sym l i).trans el) lt.le
    rw [sgn l i] at a
    have u : (s i l : ℂ) * x l * wave n (k+2) = x i * wave n (k+1) := by
      rw [mul_assoc, ← a]
      have := par i l el
      rcases (show s i l = 1 ∨ s i l = -1 by omega) with b|b <;> simp [b]
    have step : (s i j : ℂ) * x j * wave n (k+2) = x i * wave n (k+3) := by
      rw [show k+3 = k+1+2 by omega,wave_rec n (k+1)]
      rw [eq_sub_of_add_eq' h]
      push_cast
      linear_combination -u
    refine ⟨k+1,?_,step⟩
    by_contra! bad
    have a' : wave n (k+3) = 0 := by
      have nn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [show k+3 = n by omega,wave,mul_div_cancel₀ _ nn,Real.sin_pi]
    have ne' : (s i j : ℂ) ≠ 0 := by exact_mod_cast (show s i j ≠ 0 by have := par i j e; omega)
    rw [a',Complex.ofReal_zero,mul_zero] at step
    exact mul_ne_zero (mul_ne_zero ne' (nz j)) (Complex.ofReal_ne_zero.mpr (wave_pos (by omega) hk).ne') step


include sym sgn bd par pos fp hn nz ev in
theorem aligned (small : r < 2) (i j : I) :
    (s i j : ℂ) * x j * ↑‖x i‖ = ↑((m i j : ℝ) * ‖x j‖) * x i := by
  by_cases zero : m i j = 0
  · have := bd i j
    simp [zero, show s i j = 0 by omega]
  have e : m i j = 1 := by have := simple m sym d pos fp small i j; omega
  rw [e,Nat.cast_one,one_mul]
  have aux (a b : I) (h : m a b = 1) (l : d a ≤ d b) :
      (s a b : ℂ) * x b * ↑‖x a‖ = ↑‖x b‖ * x a := by
    obtain ⟨k,hk,t⟩ := propagate m s sym sgn bd par d pos fp n hn x nz ev small a b h l
    have p := wave_pos (show 0 < k+1 by omega) (show k+1 < n by omega)
    have q := wave_pos (show 0 < k+2 by omega) hk
    have norm := congrArg norm t
    have sn : ‖(s a b : ℂ)‖ = 1 := by
      have := par a b h
      rcases (show s a b = 1 ∨ s a b = -1 by omega) with b|b <;> simp [b]
    simp only [norm_mul,sn,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,abs_of_pos q] at norm
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')
    rw [mul_right_comm, t, mul_right_comm (↑‖x b‖ : ℂ), ← Complex.ofReal_mul,norm]
    push_cast
    ring
  rcases le_total (d i) (d j) with l|l
  · exact aux i j e l
  have a := aux j i ((sym j i).trans e) l
  rw [sgn j i] at a
  have := par i j e
  rcases (show s i j = 1 ∨ s i j = -1 by omega) with b|b
  · rw [b] at a ⊢
    push_cast at a ⊢
    linear_combination -a
  rw [b] at a ⊢
  push_cast at a ⊢
  linear_combination a

variable [Nonempty I]

include sym pos fp nz in
theorem compare {t : ℝ} (h : ∀ i, t * ‖x i‖ ≤ ∑ j, (m i j : ℝ) * ‖x j‖) : t ≤ r := by
  have hp : 0 < ∑ i, ‖x i‖ * d i :=
    sum_pos (fun i _ => mul_pos (norm_pos_iff.mpr (nz i)) (pos i)) univ_nonempty
  apply le_of_mul_le_mul_right _ hp
  rw [mul_sum,mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, (m i j : ℝ) * ‖x j‖ * d i := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h i) (pos i).le
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm,← fp,mul_sum]
      exact sum_congr rfl fun j _ => by rw [sym j i]; ring

include sym pos fp bd nz in
theorem bound {t : ℂ} (h : ∀ i, ∑ j, (s i j : ℂ) * x j = t * x i) : ‖t‖ ≤ r := by
  apply compare m sym d pos fp x nz
  intro i
  rw [← norm_mul, ← h]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul,Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show |s i j| ≤ (m i j : ℤ) by have := bd i j; apply abs_le.mpr; constructor <;> omega)) (norm_nonneg _)

include sym sgn bd par pos fp hn nz ev in
theorem exact_radius (small : r < 2) : 2 * Real.cos (Real.pi / n) = r := by
  have h (i : I) : ∑ j, (m i j : ℝ) * ‖x j‖ = 2 * Real.cos (Real.pi / n) * ‖x i‖ := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (nz i)
    rw [Complex.ofReal_sum,sum_mul,Complex.ofReal_mul (2 * _),mul_right_comm _ _ (x i),← ev,sum_mul]
    exact sum_congr rfl fun j _ => (aligned m s sym sgn bd par d pos fp n hn x nz ev small i j).symm
  have hp : 0 < ∑ i, ‖x i‖ * d i :=
    sum_pos (fun i _ => mul_pos (norm_pos_iff.mpr (nz i)) (pos i)) univ_nonempty
  apply mul_right_cancel₀ hp.ne'
  rw [mul_sum,mul_sum]
  calc
    _ = ∑ i, ∑ j, (m i j : ℝ) * ‖x j‖ * d i := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul,← mul_assoc,h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm,← fp,mul_sum]
      exact sum_congr rfl fun j _ => by rw [sym j i]; ring

end CatLib.Frobenius.SmallGraph
