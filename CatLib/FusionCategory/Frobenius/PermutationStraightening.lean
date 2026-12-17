/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:59:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PermutationMinor
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Straightening place permutations by alternation

For each matrix entry two equal input letters give a sign-reversing
involution. Removing the identity term expresses a permutation with a long
decreasing subsequence in terms of earlier permutations. This works over
any commutative ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PlacePermutation
open Finset Equiv
open scoped Classical

abbrev Word (d n : ℕ) := Fin n → Fin d

variable {n d : ℕ} {K : Type*} [CommRing K]

def op (K : Type*) [CommRing K] (d : ℕ) (σ : Perm (Fin n)) :
    Matrix (Word d n) (Word d n) K :=
  Matrix.of fun b c => if b ∘ σ = c then 1 else 0

theorem op_apply (σ : Perm (Fin n)) (b c : Word d n) :
    op K d σ b c = if b ∘ σ = c then 1 else 0 := rfl

def supported (s : Finset (Fin n)) : Finset (Perm (Fin n)) :=
  univ.filter (fun τ => ∀ i ∉ s, τ i = i)

@[simp] theorem mem_supported {s : Finset (Fin n)} {τ : Perm (Fin n)} :
    τ ∈ supported s ↔ ∀ i ∉ s, τ i = i := by simp [supported]

private theorem op_cancel (σ τ : Perm (Fin n)) (b c : Word d n)
    {i j : Fin n} (he : c i = c j) :
    op K d (σ * (τ * swap i j)) b c = op K d (σ * τ) b c := by
  have hc : c ∘ swap i j = c := funext (apply_swap_eq_self he)
  have h : b ∘ (σ * (τ * swap i j)) = c ↔ b ∘ (σ * τ) = c := by
    change (b ∘ (σ * τ)) ∘ swap i j = c ↔ _
    constructor
    · intro h'
      funext k
      have a := congrFun h' (swap i j k)
      simpa [apply_swap_eq_self he] using a
    · intro h'
      rw [h', hc]
  simp only [op_apply, h]

theorem alternating_zero (σ : Perm (Fin n)) {s : Finset (Fin n)} (hs : d < s.card) :
    ∑ τ ∈ supported s, ((τ.sign : ℤ) : K) • op K d (σ * τ) = 0 := by
  ext b c
  rw [Matrix.sum_apply, Matrix.zero_apply]
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := univ) (f := c) (by simpa using hs) (fun _ _ => mem_univ _)
  refine sum_involution (fun τ _ => τ * swap i j) ?_ ?_ ?_ ?_
  · intro τ _
    simp [Matrix.smul_apply, op_cancel σ τ b c he, Perm.sign_swap hij]
  · intro τ _ _ heq
    have e : swap i j = (1 : Perm (Fin n)) := mul_left_cancel (heq.trans (mul_one τ).symm)
    exact hij (by simpa using (DFunLike.congr_fun e i).symm)
  · intro τ hτ
    apply mem_supported.mpr
    intro l hl
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by rintro rfl; exact hl hi)
      (by rintro rfl; exact hl hj), mem_supported.mp hτ _ hl]
  · intro τ _
    simp [mul_assoc]

abbrev Good (d n : ℕ) := {σ : Perm (Fin n) // Retained d σ}

def basisOp (K : Type*) [CommRing K] (σ : Good d n) := op K d σ.val

theorem span_good (K : Type*) [CommRing K] (d : ℕ) (σ : Perm (Fin n)) :
    op K d σ ∈ Submodule.span K (Set.range (basisOp (d := d) (n := n) K)) := by
  let U := Submodule.span K (Set.range (basisOp (d := d) (n := n) K))
  induction σ using (InvImage.wf key wellFounded_lt).induction with
  | h σ ih =>
    by_cases hσ : Retained d σ
    · exact Submodule.subset_span ⟨⟨σ, hσ⟩, rfl⟩
    unfold Retained at hσ
    push Not at hσ
    obtain ⟨s, hs, hcard⟩ := hσ
    have hone : 1 ∈ supported s := by simp
    have ha := alternating_zero (K := K) σ hcard
    rw [← add_sum_erase _ _ hone] at ha
    simp only [map_one, Units.val_one, Int.cast_one, one_smul, mul_one] at ha
    rw [eq_neg_of_add_eq_zero_left ha]
    apply U.neg_mem
    refine U.sum_mem fun τ hτ => U.smul_mem _ (ih _ ?_)
    exact earlier hs (mem_supported.mp (mem_of_mem_erase hτ)) (ne_of_mem_erase hτ)

end CatLib.Frobenius.PlacePermutation
