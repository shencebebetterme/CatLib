/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # The rank-ten mixed Gram matrix

For two lifts of the rank-ten action, denote the free rows for the algebra
of the first lift in the second module by `Fᵢ`. Row zero has norm squared
three but pairs to two with row eight. Since the entries are integers, one
of its three summands is absent from row eight. The row relations force
this summand to have just the root as its underlying object.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions.RankTen
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private def G : Matrix (Fin 10) (Fin 10) ℤ := !![
  3,1,1,1,0,1,0,0,2,0;
  1,2,0,2,1,1,1,1,3,0;
  1,0,3,0,1,2,1,1,2,2;
  1,2,0,2,1,1,1,1,3,0;
  0,1,1,1,3,2,3,3,3,2;
  1,1,2,1,2,3,2,2,4,1;
  0,1,1,1,3,2,3,3,3,2;
  0,1,1,1,3,2,3,3,3,2;
  2,3,2,3,3,4,3,3,7,1;
  0,0,2,0,2,1,2,2,1,3]

private theorem entries : ∀ i j, Model.r10.leftGram i j = G i j := by decide +kernel

/-- Every nonnegative integral factor of the mixed Gram matrix contains
the first standard basis vector. No number of columns is prescribed. -/
theorem root_column {J : Type*} [Fintype J] (F : Matrix (Fin 10) J ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = Model.r10.leftGram) :
    ∃ j, ∀ i, F i j = if i = Model.r10.root then 1 else 0 := by
  have g (i k : Fin 10) : F i ⬝ᵥ F k = G i k :=
    (congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => M i k) gram).trans (entries i k)
  have a : F 0 ⬝ᵥ F 0 = 3 := g 0 0
  have b : F 0 ⬝ᵥ F 8 = 2 := g 0 8
  have notle : ¬ ∀ j, F 0 j ≤ F 8 j := by
    intro le
    have eq : F 0 ⬝ᵥ F 0 ≤ F 0 ⬝ᵥ F 8 :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (nn 0 j)
    omega
  obtain ⟨j,hj⟩ := not_forall.mp notle
  have bound : F 0 j * F 0 j ≤ 3 :=
    (Finset.single_le_sum (f := fun l => F 0 l * F 0 l)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq a
  have j₀ : F 0 j = 1 := by
    have := nn 8 j
    nlinarith
  have j₈ : F 8 j = 0 := by have := nn 8 j; omega
  have vanish (i : Fin 10) (eq : G 0 i = 0) : F i j = 0 := by
    have le : F 0 j * F i j ≤ 0 :=
      (Finset.single_le_sum (f := fun l => F 0 l * F i l)
        (fun l _ => mul_nonneg (nn 0 l) (nn i l)) (Finset.mem_univ j)).trans_eq
          ((g 0 i).trans eq)
    rw [j₀, one_mul] at le
    exact le.antisymm (nn i j)
  have j₄ := vanish 4 rfl
  have j₆ := vanish 6 rfl
  have j₇ := vanish 7 rfl
  have j₉ := vanish 9 rfl
  have h₁ : F 8 - F 1 - F 5 = 0 := by
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, g]
    decide +kernel
  have h₂ : F 8 - F 3 - F 5 = 0 := by
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, g]
    decide +kernel
  have h₃ : F 2 + F 4 - F 5 - F 9 = 0 := by
    apply dotProduct_self_eq_zero.mp
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, g]
    decide +kernel
  have u := congrFun h₁ j
  have v := congrFun h₂ j
  have w := congrFun h₃ j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at u v w
  have n₁ := nn 1 j
  have n₅ := nn 5 j
  refine ⟨j, ?_⟩
  change ∀ i : Fin 10, F i j = if i = 0 then 1 else 0
  intro i
  fin_cases i <;> norm_num <;> omega

end CatLib.MoritaClassification.Actions.RankTen
