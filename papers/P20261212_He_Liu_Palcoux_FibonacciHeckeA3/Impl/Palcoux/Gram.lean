/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Based
public import CatLib.FusionCategory.Center.RestrictionGram
public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Dimension.GoldenRatio
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Central restriction for the noncommutative based ring of rank seven

We compute the Gram of restriction, its kernel relations, and its four
nonzero eigenvalues. The basis of eigenvectors is normalized to read off
the distinguished columns of the modular matrix directly.

See S. Palcoux, *Noncommutative Grothendieck rings of complex fusion
categories: rank 7*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

def G : Matrix (Fin 7) (Fin 7) ℕ :=
  !![7,7,7,6,6,13,27;
     7,36,36,39,39,75,160;
     7,36,36,39,39,75,160;
     6,39,39,49,49,88,187;
     6,39,39,49,49,88,187;
     13,75,75,88,88,163,347;
     27,160,160,187,187,347,753]

theorem gram_based : HeckeCenter.Exceptional.based.restrictionGram = G := by
  ext i j
  unfold FusionTable.restrictionGram
  simp only [Matrix.of_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  revert i j
  decide +kernel

theorem gram_rank : (G.map (Nat.castRingHom ℂ)).rank ≤ 4 := by
  let U : Matrix (Fin 7) (Fin 4) ℕ := Matrix.of fun i j => G i (![0,1,3,6] j)
  let V : Matrix (Fin 4) (Fin 7) ℕ :=
    !![1,0,0,0,0,0,0;0,1,1,0,0,1,0;0,0,0,1,1,1,0;0,0,0,0,0,0,1]
  have h : G = U * V := by
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    revert i j
    decide +kernel
  rw [h,Matrix.map_mul (f := Nat.castRingHom ℂ)]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (U.map (Nat.castRingHom ℂ)))

/-- Columns indexed by the vacuum, its conjugate, the two-dimensional
character, and the remaining one-dimensional character. -/
def weights : Fin 4 → ℕ := ![1,1,2,1]

def value : Fin 4 → ℂ :=
  ![300 + 480 * (φ : ℂ),780 - 480 * (φ : ℂ),8,5]

def A : Matrix (Fin 7) (Fin 4) ℤ :=
  !![26,10,30,24;
     -22,-8,15,0;
     -22,-8,15,0;
     4,2,-15,24;
     4,2,-15,24;
     -18,-6,0,24;
     16,8,0,-24]

def B : Matrix (Fin 7) (Fin 4) ℤ :=
  !![-16,16,0,0;
     14,-14,0,0;
     14,-14,0,0;
     -2,2,0,0;
     -2,2,0,0;
     12,-12,0,0;
     -8,8,0,0]

def W : Matrix (Fin 7) (Fin 4) ℂ :=
  Matrix.of fun i j => ((A i j : ℂ) + B i j * (φ : ℂ)) / 120

theorem phi_sq : (φ : ℂ) ^ 2 = (φ : ℂ) + 1 := by
  exact_mod_cast Real.goldenRatio_sq

theorem value_injective : Function.Injective value := by
  let a : Fin 4 → ℤ := ![300,780,8,5]
  let b : Fin 4 → ℤ := ![480,-480,0,0]
  have h (i) : value i = (a i : ℂ) + b i * (φ : ℂ) := by
    fin_cases i <;> norm_num [value,a,b]
    all_goals ring
  intro i j e
  rw [h,h] at e
  have ee : (a i : ℝ) + b i * φ = a j + b j * φ := by exact_mod_cast e
  exact (show ∀ x y, a x = a y → x = y by decide) i j (GoldenRatio.coeff ee).1

theorem vacuum_value (j : Fin 4) : value j * W 0 j = (weights j : ℂ) := by
  have sq := phi_sq
  unfold W value
  generalize (φ : ℂ) = t at sq ⊢
  fin_cases j <;> norm_num [A,B,weights] <;> linear_combination -64 * sq

theorem weights_ne (j : Fin 4) : (weights j : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr ((show ∀ i, weights i ≠ 0 by decide) j)

theorem value_ne (j : Fin 4) : value j ≠ 0 :=
  left_ne_zero_of_mul (by rw [vacuum_value]; exact weights_ne j)

theorem W_ne (j : Fin 4) : W 0 j ≠ 0 :=
  right_ne_zero_of_mul (by rw [vacuum_value]; exact weights_ne j)

theorem W_sum (i : Fin 7) :
    ∑ j : Fin 4, W i j * (weights j : ℂ) = if i = 0 then 1 else 0 := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ,W,A,B,weights] <;> ring

theorem W_eigen :
    (G.map (Nat.castRingHom ℂ)) * W = W * diagonal value := by
  let a : Fin 4 → ℤ := ![300,780,8,5]
  let b : Fin 4 → ℤ := ![480,-480,0,0]
  have h (i) : value i = (a i : ℂ) + b i * (φ : ℂ) := by
    fin_cases i <;> norm_num [value,a,b]
    all_goals ring
  have f : ∀ i j, ∑ k, (G i k : ℤ) * A k j = A i j * a j + B i j * b j := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    decide +kernel
  have g : ∀ i j, ∑ k, (G i k : ℤ) * B k j = A i j * b j + B i j * a j + B i j * b j := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    decide +kernel
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_diagonal]
  calc
    _ = (((∑ k, (G i k : ℤ) * A k j : ℤ) : ℂ) +
        ((∑ k, (G i k : ℤ) * B k j : ℤ) : ℂ) * (φ : ℂ)) / 120 := by
      simp only [Int.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      simp only [W,Matrix.of_apply,Matrix.map_apply,Nat.coe_castRingHom,Int.cast_mul,Int.cast_natCast]
      ring
    _ = _ := by
      rw [f,g,h]
      simp only [W,Matrix.of_apply,Int.cast_add,Int.cast_mul]
      linear_combination -(B i j : ℂ) * (b j : ℂ) / 120 * phi_sq

end Palcoux
end CatLib.MoritaClassification
