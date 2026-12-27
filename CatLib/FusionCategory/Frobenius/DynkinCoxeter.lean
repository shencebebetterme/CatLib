/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:38:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DynkinAngles

/-! # The Coxeter number from the spectral radius

The signed error in the sine recurrence has a fixed sign on every arm.
Summation at the center forces the given positive eigenvalue to
equal the predicted value 2 cos(π/h).
-/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix Frobenius.SmallGraph Dynkin
open scoped Classical
set_option maxHeartbeats 600000

universe u
variable {G : RootedGraph.{u}} {r : ℝ} (d : G.V → ℝ) (pos : ∀ i, 0 < d i)
    (fp : ∀ i, ∑ j ∈ G.neighbors i, d j = r * d i)

include pos fp in
private theorem Arm.compare_aux {p x : G.V} {n : ℕ} (a : G.Arm p x n)
    (h : ℕ) (lt : n+2 < h) :
    (r-value h) * (d x * wave h (n+2) - d p * wave h (n+1)) ≤ 0 := by
  induction a with
  | @leaf p x e =>
    have eq : G.neighbors x = {p} := by
      ext i
      rw [mem_neighbors,mem_singleton]
      exact ⟨e.only i,fun a => a.symm ▸ zero_lt_one.trans_eq e.edge.symm⟩
    have q := fp x
    rw [eq,sum_singleton] at q
    simp only [Nat.zero_add,two,q]
    have u := wave_pos (show 0 < 1 by omega) (show 1 < h by omega)
    have v : 0 ≤ (r-value h)^2 * d x * wave h 1 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (pos x).le) u.le
    linear_combination v
  | @step p x y n e ne all tail ih =>
    have q := fp x
    rw [all,sum_insert (by simp [ne]),sum_singleton] at q
    rw [Dynkin.rec h (n+1),eq_sub_of_add_eq q]
    have u := wave_pos (show 0 < n+2 by omega) (show n+2 < h by omega)
    have v : 0 ≤ (r-value h)^2 * d x * wave h (n+2) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (pos x).le) u.le
    linear_combination ih (by omega) + v

include pos fp in
private theorem Arm.compare {p x : G.V} {n : ℕ} (a : G.Arm p x n)
    (h : ℕ) (lt : n+2 < h) :
    (r-value h) * (d x - ratio h n * d p) ≤ 0 := by
  have l := a.compare_aux d pos fp h lt
  apply le_of_mul_le_mul_right _ (wave_pos (show 0 < n+2 by omega) lt)
  rw [zero_mul,mul_assoc,sub_mul (d x),mul_right_comm (ratio h n),ratio,
    div_mul_cancel₀ _ (wave_pos (by omega) lt).ne',mul_comm _ (d p)]
  exact l

include pos fp in
theorem IsADEAt.value_eq {p : G.V} {h : ℕ} (shape : G.IsADEAt p h) :
    r = value h := by
  suffices z : (r-value h) * ((∑ i ∈ G.neighbors p, d i) - value h * d p) ≤ 0 by
    rw [fp,← sub_mul,← mul_assoc,← sq] at z
    by_contra ne
    exact (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (pos p)).not_ge z
  cases shape with
  | single all => simp [all,value,Real.cos_pi_div_two]
  | @endpoint x n all a =>
    rw [all,sum_singleton]
    simpa only [Dynkin.endpoint] using a.compare d pos fp (n+3) (by omega)
  | @path x y n m all ne a b =>
    let h := n+m+4
    rw [all,sum_insert (by simp [ne]),sum_singleton]
    have e := Dynkin.path n m
    linear_combination a.compare d pos fp h (by omega) + b.compare d pos fp h (by omega) +
      (r-value h)*d p * e
  | @fork x y z n all xy xz yz a b c =>
    let h := 2*(n+3)
    rw [all,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton]
    have e := Dynkin.fork n
    linear_combination a.compare d pos fp h (by omega) + b.compare d pos fp h (by omega) +
      c.compare d pos fp h (by omega) + (r-value h)*d p * e
  | @exceptional x y z n all xy xz yz a b c lo hi =>
    let h := if n=1 then 12 else if n=2 then 18 else 30
    have l : 5 < h := by dsimp [h]; split_ifs <;> omega
    rw [all,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton]
    have e := Dynkin.exceptional n lo hi
    linear_combination a.compare d pos fp h (by omega) + b.compare d pos fp h (by omega) +
      c.compare d pos fp h (by omega) + (r-value h)*d p * e

theorem IsADEAt.two_le {p : G.V} {h : ℕ} (shape : G.IsADEAt p h) : 2 ≤ h := by
  cases shape <;> first | omega | split_ifs <;> omega

/-- The eigenvalue attached to level h−2 gives an ADE diagram whose Coxeter
number is exactly h. -/
theorem dynkin_of_eigenvalue (G : RootedGraph.{u}) {h : ℕ} (hn : 2 ≤ h)
    (d : G.V → ℝ) (pos : ∀ i, 0 < d i)
    (ev : G.adj *ᵥ d = (2 * Real.cos (Real.pi / h)) • d) :
    ∃ p, G.IsADEAt p h := by
  have bound {n : ℕ} (ne : 2 ≤ n) : Real.pi / n ≤ Real.pi := by
    exact div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ n by omega))
  have small : 2 * Real.cos (Real.pi / h) < 2 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (bound hn)
      (div_pos Real.pi_pos (by exact_mod_cast (show 0 < h by omega)))
    rw [Real.cos_zero] at this
    linarith
  obtain ⟨p,l,shape⟩ := G.exists_ade d pos ev small
  choose m hm using G.nat
  have sym (a b) : m a b = m b a := Nat.cast_injective (R := ℝ) (by
    rw [← hm, ← hm, G.flip])
  have fp (i) : ∑ j, (m i j : ℝ) * d j = value h * d i := by
    simp only [← hm]
    exact congrFun ev i
  have eq (i) : ∑ j ∈ G.neighbors i, d j = value h * d i := by
    rw [← fp, neighbors,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [hm]
    have := simple m sym d pos fp small i j
    rcases (show m i j = 0 ∨ m i j = 1 by omega) with e|e <;> simp [e]
  have e := shape.value_eq d pos eq
  have ne : 0 < h := by omega
  have lt : 0 < l := by have := shape.two_le; omega
  have v : Real.pi / h = Real.pi / l := by
    apply Real.strictAntiOn_cos.injOn ⟨by positivity,bound hn⟩ ⟨by positivity,bound shape.two_le⟩
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e
  obtain rfl : h = l := by
    have q := (div_eq_div_iff (by positivity : (h:ℝ) ≠ 0) (by positivity : (l:ℝ) ≠ 0)).mp v
    exact_mod_cast (mul_left_cancel₀ Real.pi_pos.ne' q).symm
  exact ⟨p,shape⟩

end CatLib.RootedGraph
