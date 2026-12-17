/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.FifthMoments

/-! # Counting fifth-root pairs in the ten residual twists -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux.Last.Layer
open scoped Classical ComplexConjugate
set_option maxHeartbeats 600000

variable {L : Type*} [Fintype L] {t : L → ℂ} {w : ℂ} (d : Layer t w)

omit [Fintype L] in
private theorem small (v : L → ℂ) (norm : ∀ i, ‖v i‖ = 1)
    (s : Finset L) (count : s.card = 2 ∨ s.card = 3)
    (one : ∑ i ∈ s, v i ^ 1 = 1) (two : ∑ i ∈ s, v i ^ 2 = 1) : False := by
  have nz (i) : v i ≠ 0 := norm_ne_zero_iff.mp (by simp [norm])
  have atom (i) : v i * conj (v i) = 1 := by simp [Complex.mul_conj',norm]
  rcases count with h | h
  · obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp h
    simp [ne] at one two
    apply mul_ne_zero (nz x) (nz y)
    linear_combination (v x + v y + 1) * one / 2 - two / 2
  · obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp h
    simp [xy,xz,yz] at one two
    have c := congrArg (conj : ℂ → ℂ) one
    simp only [map_add,map_one] at c
    apply mul_ne_zero (mul_ne_zero (nz x) (nz y)) (nz z)
    linear_combination (v x + v y + v z + 1) * one / 2 - two / 2 -
      v x * v y * v z * c + v y * v z * atom x + v x * v z * atom y + v x * v y * atom z

private theorem bound (j : Fin 5) : |(d.P j 3).re| ≤ ((d.part j).card : ℝ) := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simp [norm_pow,d.norm]

omit [Fintype L] in
private theorem rigid (s : Finset L) (f : L → ℂ) (norm : ∀ i, ‖f i‖ = 1)
    (mass : (∑ i ∈ s, f i).re = (s.card : ℝ)) (i : L) (hi : i ∈ s) : f i = 1 := by
  have h := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ s) =>
    (Complex.re_le_norm (f i)).trans_eq (norm i))).mp
      (by simpa [Complex.re_sum] using mass) i hi
  have sq := Complex.norm_sub_one_sq_eq_of_norm_eq_one (norm i)
  rw [h,sub_self,mul_zero] at sq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp sq))

theorem empty (j : Fin 5) (e : (d.part j).card = 0) (n : ℕ) : d.P j n = 0 := by
  simp [P,test,Finset.card_eq_zero.mp e]

theorem four_pairs (card : Fintype.card L = 10) (h : d.Moments) :
    (d.part 1).card + (d.part 2).card = 4 := by
  have len := d.total card
  have a := abs_le.mp (d.bound 1)
  have b := abs_le.mp (d.bound 2)
  have m := congrArg Complex.re h.d3
  norm_num at m
  have lo : 4 ≤ (d.part 1).card + (d.part 2).card := by
    exact_mod_cast (show (4 : ℝ) ≤ (d.part 1).card + (d.part 2).card by linarith)
  by_contra neg
  have cn : (d.part 0).card = 0 := by omega
  have c1 := h.c1
  have c2 := h.c2
  have c3 := h.c3
  rw [d.empty _ cn] at c1 c2 c3
  have p1 : d.P 2 1 = 1 := by linear_combination -c1/2-h.d1/2
  have p2 : d.P 2 2 = 1 := by linear_combination -c2/2-h.d2/2
  have m' := congrArg Complex.re c3
  norm_num at m'
  have la : 2 ≤ (d.part 1).card := by
    exact_mod_cast (show (2 : ℝ) ≤ (d.part 1).card by linarith)
  have lb : 2 ≤ (d.part 2).card := by
    exact_mod_cast (show (2 : ℝ) ≤ (d.part 2).card by linarith)
  exact small d.v d.norm (d.part 2) (by omega) p1 p2

private theorem power_sum_conj (j : Fin 5) (c : ℂ)
    (cube : ∀ i ∈ d.part j, d.v i ^ 3 = c) : d.P j 2 = c * conj (d.P j 1) := by
  simp only [P,test,pow_one,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← cube i hi,pow_succ _ 2,mul_assoc,Complex.mul_conj',d.norm]
  simp

private theorem lower (j : Fin 5) (cube : ∀ i ∈ d.part j, d.v i ^ 3 = 1)
    (p1 : d.P j 1 = -2) (p2 : d.P j 2 = -2) : 4 ≤ (d.part j).card := by
  have pos : 0 ≤ (∑ i ∈ d.part j, (1 + d.v i ^ 1 + d.v i ^ 2)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i hi => ?_
    have h : (d.v i - 1) * (1 + d.v i ^ 1 + d.v i ^ 2) = 0 := by
      linear_combination cube i hi
    rcases mul_eq_zero.mp h with e | e
    · norm_num [sub_eq_zero.mp e]
    · rw [e]; simp
  simp only [P,test] at p1 p2
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,p1,p2] at pos
  norm_num at pos
  exact pos

structure Count : Prop where
  a : (d.part 1).card = 4
  b : (d.part 2).card = 0
  c : (d.part 0).card = 2
  alpha : ∀ i ∈ d.part 1, d.v i ^ 3 = 1
  gamma : ∀ i ∈ d.part 0, d.v i ^ 3 = 1

theorem count (card : Fintype.card L = 10) (h : d.Moments) : d.Count := by
  have fp := d.four_pairs card h
  have fp' : ((d.part 1).card : ℝ) + (d.part 2).card = 4 := by exact_mod_cast fp
  have c : (d.part 0).card = 2 := by have := d.total card; omega
  have a := abs_le.mp (d.bound 1)
  have b := abs_le.mp (d.bound 2)
  have m := congrArg Complex.re h.d3
  norm_num at m
  have alpha : ∀ i ∈ d.part 1, d.v i ^ 3 = 1 :=
    rigid _ _ (fun i => by simp [norm_pow,d.norm]) (show (d.P 1 3).re = _ by linarith)
  have beta (i) (hi : i ∈ d.part 2) : d.v i ^ 3 = -1 := by
    have m' : (-d.P 2 3).re = (d.part 2).card := by rw [Complex.neg_re]; linarith
    simp only [P,test,← Finset.sum_neg_distrib] at m'
    exact neg_eq_iff_eq_neg.mp (rigid _ (fun j => -(d.v j ^ 3)) (fun j =>
      by simp [norm_pow,d.norm]) m' i hi)
  have a2 := d.power_sum_conj 1 1 alpha
  have b2 := d.power_sum_conj 2 (-1) beta
  have md := congrArg (conj : ℂ → ℂ) h.d1
  simp only [map_sub,map_neg,map_ofNat] at md
  have pa : d.P 1 2 = -2 := by linear_combination (h.d2 + md + a2 + b2)/2
  have pa' : d.P 1 1 = -2 := by
    rw [one_mul] at a2
    simpa [map_ofNat] using congrArg (conj : ℂ → ℂ) (a2.symm.trans pa)
  have low := d.lower _ alpha pa' pa
  have z : (d.part 2).card = 0 := by omega
  have zero := d.empty 2 z 3
  have c3 : d.P 0 3 = 2 := by linear_combination (h.c3 + h.d3)/2 + zero
  exact ⟨by omega,z,c,alpha,rigid _ _ (fun i => by simp [norm_pow,d.norm])
    (show (d.P 0 3).re = ((d.part 0).card : ℝ) by norm_num [c3,c])⟩

end CatLib.MoritaClassification.Palcoux.Last.Layer
