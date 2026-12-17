/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:19:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CayleyCycle
public import CatLib.FusionCategory.Frobenius.PermutationStraightening
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Cayley's determinant identity and the normalization of averaging

Insert one new point into a permutation of a set of size `r`. The fixed
point contributes the exponent and the other `r` insertions each contribute
one. Iterating the identity gives the factorial pairing of two equal powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Cayley
open Finset MvPolynomial Equiv Fischer PlacePermutation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {d : ℕ} {s : Finset (Fin d)} {b : Fin d} {K : Type*} [Field K] [CharZero K]

private theorem supported_image {τ : Perm (Fin d)} (ht : τ ∈ supported s) {i : Fin d}
    (hi : i ∈ s) : τ i ∈ s := by
  by_contra h
  apply h
  rwa [τ.injective (mem_supported.mp ht _ h)]

private theorem supported_preimage {τ : Perm (Fin d)} (ht : τ ∈ supported s) {i : Fin d}
    (hi : i ∈ s) : τ.symm i ∈ s := by
  by_contra h
  have he := mem_supported.mp ht _ h
  rw [τ.apply_symm_apply] at he
  exact h (he ▸ hi)

omit [CharZero K] in
private theorem insertion_sum (hb : b ∉ s) (f : Perm (Fin d) → K) :
    ∑ σ ∈ supported (insert b s), f σ =
      ∑ a ∈ insert b s, ∑ τ ∈ supported s, f (swap b a * τ) := by
  rw [← sum_product (f := fun z : Fin d × Perm (Fin d) => f (swap b z.1 * z.2))]
  symm
  refine sum_bij (fun z _ => swap b z.1 * z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, τ⟩ h
    obtain ⟨ha, ht⟩ := mem_product.mp h
    refine mem_supported.mpr fun i hi => ?_
    rw [Perm.mul_apply, mem_supported.mp ht i (fun he => hi (mem_insert_of_mem he))]
    exact swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (mem_insert_self ..) hi).symm
      (ne_of_mem_of_not_mem ha hi).symm
  · rintro ⟨a, τ⟩ h ⟨a', τ'⟩ h' he
    have e := DFunLike.congr_fun he b
    change swap b a (τ b) = swap b a' (τ' b) at e
    rw [mem_supported.mp (mem_product.mp h).2 b hb,
      mem_supported.mp (mem_product.mp h').2 b hb, swap_apply_left, swap_apply_left] at e
    subst a'
    exact Prod.ext rfl (mul_left_cancel he)
  · intro σ hσ
    have ha := supported_image hσ (mem_insert_self b s)
    have ht : swap b (σ b) * σ ∈ supported s := by
      refine mem_supported.mpr fun i hi => ?_
      by_cases he : i = b
      · subst i; simp
      have hh := mem_supported.mp hσ i (by simp [he, hi])
      rw [Perm.mul_apply, hh]
      exact swap_apply_of_ne_of_ne he (fun h => he (σ.injective (hh.trans h)))
    exact ⟨(σ b, swap b (σ b) * σ), mem_product.mpr ⟨ha, ht⟩, by simp [← mul_assoc]⟩

theorem term_sum (n : ℕ) (s : Finset (Fin d)) :
    ∑ τ ∈ supported s, term K n s τ = ((n+1).ascFactorial s.card : K) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : supported (∅ : Finset (Fin d)) = {1} := by
      ext τ
      simp [Equiv.ext_iff]
    rw [he, sum_singleton, term, mixed, partials]
    simp [value_D]
  | @insert b s hb ih =>
    rw [insertion_sum hb, sum_insert hb]
    have he (a : Fin d) (ha : a ∈ s) :
        (∑ τ ∈ supported s, term K n (insert b s) (swap b a * τ)) =
          ∑ τ ∈ supported s, term K n s τ :=
      sum_congr rfl fun τ hτ => term_insert n hb (mem_supported.mp hτ b hb)
        ha (supported_preimage hτ ha)
    have hf : (∑ τ ∈ supported s, term K n (insert b s) (swap b b * τ)) =
        (n + 1 : K) * ∑ τ ∈ supported s, term K n s τ := by
      rw [mul_sum]
      refine sum_congr rfl fun τ hτ => ?_
      rw [show swap b b = (1 : Perm (Fin d)) from swap_self b, one_mul, term_fixed n hb (mem_supported.mp hτ b hb)]
    rw [hf, sum_congr rfl he, sum_const, nsmul_eq_mul, ← add_mul, ih, card_insert_of_notMem hb,
      Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]

theorem cayley (d n : ℕ) :
    omega (D (Fin d) K ^ (n+1)) = ((n+1).ascFactorial d : K) • (D (Fin d) K ^ n) := by
  rw [omega_pow]
  have he := term_sum (K := K) n (univ : Finset (Fin d))
  rw [show supported (univ : Finset (Fin d)) = univ by ext; simp,
    card_univ, Fintype.card_fin] at he
  rw [← he]
  congr 1
  rw [omega, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [smul_eq_C_mul, map_mul, term, show ∀ k, value (1 : Matrix (Fin d) (Fin d) K) (C k) = k
    from fun k => eval_C k]
  rfl

def normalization (d m : ℕ) := ∏ i ∈ range d, (i+1).ascFactorial m

theorem normalization_succ (d n : ℕ) :
    normalization d (n+1) = (n+1).ascFactorial d * normalization d n := by
  simp only [normalization, Nat.ascFactorial_succ, prod_mul_distrib]
  rw [Nat.ascFactorial_eq_prod_range (n+1) d]
  congr 1
  exact prod_congr rfl fun i _ => by omega

theorem inner_D_pow (d n : ℕ) :
    inner (D (Fin d) K ^ n) (D (Fin d) K ^ n) = (normalization d n : K) := by
  induction n with
  | zero => simp [normalization, inner_one]
  | succ n ih =>
    conv_lhs =>
      arg 1
      rw [pow_succ]
    rw [← inner_omega, cayley, map_smul, smul_eq_mul, ih, normalization_succ, Nat.cast_mul]

end CatLib.Frobenius.Cayley
