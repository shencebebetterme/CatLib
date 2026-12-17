/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:39:17 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDKernel

/-! # The even orthogonal vector kernel is palindromic

The inverse pairs of vector letters give palindromic quadratic factors,
so only the elementary characters of degrees zero through n are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open Polynomial Finset
open scoped Classical

variable {n : ℕ} (hn : 4 ≤ n) (k : ℕ)

theorem poly_reflect (b : Fin n → ℕ) :
    (poly hn k b).natDegree ≤ 2*n ∧ (poly hn k b).reflect (2*n) = poly hn k b := by
  simpa only [poly,card_univ,Fintype.card_fin] using
    VectorKernel.prod_reflect (letter hn k b) (letter_ne_zero hn k b) univ

theorem elementary_symm (b : Fin n → ℕ) (i : ℕ) (hi : i ≤ 2*n) :
    elementary hn k b i = elementary hn k b (2*n-i) := by
  unfold elementary
  conv_lhs => rw [← (poly_reflect hn k b).2, coeff_reflect, revAt_le hi]

theorem kernel_mem (z : ℂ) :
    (fun b => kernel hn k b z) ∈ Submodule.span ℂ
      (Set.range (fun m : Fin (n+1) => fun b => elementary hn k b m.val)) := by
  let E (m : ℕ) := fun b => elementary hn k b m
  have he : (fun b => kernel hn k b z) = ∑ m ∈ range (2*n+1), z^m • E m := by
    funext b
    rw [← eval_poly, eval_eq_sum_range' (Nat.lt_succ_of_le (poly_reflect hn k b).1),
      Finset.sum_apply]
    exact sum_congr rfl fun m _ => mul_comm _ _
  rw [he]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have h := mem_range.mp hm
  by_cases h' : m ≤ n
  · exact ⟨⟨m,by omega⟩,rfl⟩
  exact ⟨⟨2*n-m,by omega⟩,funext fun b => (elementary_symm hn k b m (by omega)).symm⟩

end CatLib.WZW.TypeD
