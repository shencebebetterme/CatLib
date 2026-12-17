/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:07:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TensorCommutant

/-! # Regroup occurrences of tensor slots by color

The indexing equivalence is arbitrary. Every bijection between positive
and negative slots is represented by a permutation after regrouping.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PlacePermutation
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I J : Type*} [Fintype J] {d : I → ℕ} {K : Type*} [Field K]
    (p : J → I → ℕ)

def total (i : I) := ∑ j, p j i

def position (i : I) : (Σ j, Fin (p j i)) ≃ Fin (total p i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, total])

abbrev Columns (d : I → ℕ) (p : J → I → ℕ) := ∀ j, Words d (p j)

def splitWord (d : I → ℕ) (p : J → I → ℕ) :
    Words d (total p) ≃ Columns d p where
  toFun b j i k := b i (position p i ⟨j, k⟩)
  invFun c i k := c ((position p i).symm k).1 i ((position p i).symm k).2
  left_inv b := by
    funext i k
    simp
  right_inv c := by
    funext j i k
    exact congrArg (fun t : Σ j, Fin (p j i) => c t.1 i t.2)
      ((position p i).symm_apply_apply ⟨j, k⟩)

variable [Fintype I]

theorem tensorPower_total (g : Matrices d K) (b c : Words d (total p)) :
    tensorPower (total p) g b c =
      ∏ j, tensorPower (p j) g (splitWord d p b j) (splitWord d p c j) := by
  simp only [tensorPower, Matrix.of_apply]
  rw [prod_comm (f := fun j i => ∏ k, g i (splitWord d p b j i k) (splitWord d p c j i k))]
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp (position p i) (fun k => g i (b i k) (c i k)), Fintype.prod_sigma]
  rfl

theorem tensorPower_join (g : Matrices d K) (b c : Columns d p) :
    tensorPower (total p) g ((splitWord d p).symm b) ((splitWord d p).symm c) =
      ∏ j, tensorPower (p j) g (b j) (c j) := by
  simp [tensorPower_total]

variable {p} {q : J → I → ℕ}

/-- Test a coefficient matrix on one copy of each selected tensor. -/
def pair (x : ∀ j, Matrix (Words d (p j)) (Words d (q j)) K) :
    Matrix (Words d (total q)) (Words d (total p)) K →ₗ[K] K where
  toFun A := ∑ b, ∑ c, (∏ j, x j (splitWord d p b j) (splitWord d q c j)) * A c b
  map_add' A B := by simp [mul_add, sum_add_distrib]
  map_smul' t A := by
    simp [mul_sum, mul_left_comm]

theorem pair_apply (x : ∀ j, Matrix (Words d (p j)) (Words d (q j)) K)
    (A : Matrix (Words d (total q)) (Words d (total p)) K) :
    pair x A = ∑ b : Columns d p, ∑ c : Columns d q, (∏ j, x j (b j) (c j)) *
      A ((splitWord d q).symm c) ((splitWord d p).symm b) := by
  simp only [pair, LinearMap.coe_mk, AddHom.coe_mk]
  refine Fintype.sum_equiv (splitWord d p) _ _ fun b => ?_
  refine Fintype.sum_equiv (splitWord d q) _ _ fun c => ?_
  simp

end CatLib.Frobenius.PlacePermutation
