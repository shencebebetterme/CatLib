/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:18:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CayleyRows

/-! # Inserting a point in a cycle of mixed derivatives

When the inserted point is fixed the factor is the exponent. Otherwise
the commutator at the unique predecessor contributes a minus sign, which
cancels the change of permutation sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Cayley
open Finset MvPolynomial Equiv Fischer
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K] [CharZero K]

def mixed (s : Finset J) (τ : Perm J) (f : Poly J K) :=
  partials s (fun i => (τ i, i)) f

variable {s : Finset J} {a b i : J} {σ τ : Perm J}

theorem mixed_insert (hi : i ∉ s) (τ : Perm J) (f : Poly J K) :
    mixed (insert i s) τ f = pderiv (τ i, i) (mixed s τ f) := by
  apply inner_ext
  intro q
  rw [← inner_mul_X, mixed, mixed, inner_partials, inner_partials, prod_insert hi, mul_assoc]

omit [DecidableEq J] in
theorem mixed_congr (h : ∀ j ∈ s, σ j = τ j) (f : Poly J K) :
    mixed s σ f = mixed s τ f := by
  apply inner_ext
  intro q
  rw [mixed, mixed, inner_partials, inner_partials]
  rw [prod_congr rfl (show ∀ j ∈ s, (X (σ j, j) : Poly J K) = X (τ j, j)
    from fun j hj => by rw [h j hj])]

omit [DecidableEq J] in
theorem mixed_zero (s : Finset J) (τ : Perm J) : mixed s τ (0 : Poly J K) = 0 := by
  apply inner_ext
  intro q
  simp [mixed, inner_partials]

omit [DecidableEq J] in
theorem mixed_smul (s : Finset J) (τ : Perm J) (k : K) (f : Poly J K) :
    mixed s τ (k • f) = k • mixed s τ f := by
  apply inner_ext
  intro q
  simp [mixed, inner_partials]

theorem mixed_row (h : ∀ j ∈ s, τ j ≠ b) (f : Poly J K) :
    mixed s τ (row a b f) = row a b (mixed s τ f) := by
  induction s using Finset.induction_on with
  | empty => simp [mixed, partials]
  | @insert i s hi ih =>
    rw [mixed_insert hi, mixed_insert hi, ih (fun j hj => h _ (mem_insert_of_mem hj)),
      row_comm, ite_eq_right (h i (mem_insert_self ..)), add_zero]

def term (K : Type*) [Field K] (n : ℕ) (s : Finset J) (τ : Perm J) : K :=
  ((τ.sign : ℤ) : K) * value 1 (mixed s τ (D J K ^ (n + 1)))

theorem term_fixed (n : ℕ) (hb : b ∉ s) (ht : τ b = b) :
    term K n (insert b s) τ = (n + 1 : K) * term K n s τ := by
  have hn (j) (hj : j ∈ s) : τ j ≠ b :=
    fun he => hb ((τ.injective (he.trans ht.symm)) ▸ hj)
  rw [term, term, mixed_insert hb, ht, ← value_row, ← mixed_row hn, row_power, ite_eq_left rfl,
    mixed_smul, smul_eq_C_mul, map_mul, show ∀ k, value (1 : Matrix J J K) (C k) = k
      from fun k => eval_C k, mul_left_comm]

/-- Remove `b` from its cycle. The remaining permutation is `τ`. -/
theorem term_insert (n : ℕ) (hb : b ∉ s) (ht : τ b = b)
    (ha : a ∈ s) (hi : τ.symm a ∈ s) :
    term K n (insert b s) (swap b a * τ) = term K n s τ := by
  let f := D J K ^ (n+1)
  let i := τ.symm a
  let σ := swap b a * τ
  have hab : a ≠ b := ne_of_mem_of_not_mem ha hb
  have hσ : σ i = b := by simp [σ, i]
  have hτ : τ i = a := τ.apply_symm_apply _
  have hs : ∀ j ∈ s.erase i, σ j = τ j := by
    intro j hj
    exact swap_apply_of_ne_of_ne
      (fun he => hb ((τ.injective (he.trans ht.symm)) ▸ mem_of_mem_erase hj))
      (τ.injective.ne (ne_of_mem_erase hj) ∘ fun h => h.trans hτ.symm)
  have hn (j) (hj : j ∈ s.erase i) : σ j ≠ b :=
    fun he => ne_of_mem_erase hj (σ.injective (he.trans hσ.symm))
  have he (ρ : Perm J) (q : Poly J K) :
      mixed s ρ q = pderiv (ρ i, i) (mixed (s.erase i) ρ q) := by
    conv_lhs => rw [← insert_erase hi]
    exact mixed_insert (notMem_erase i s) ρ q
  have h : mixed s σ (row a b f) = row a b (mixed s σ f) + mixed s τ f := by
    rw [he, mixed_row hn, hσ, row_comm, ite_eq_left rfl, he σ f, hσ, he τ f,
      mixed_congr hs, hτ]
  have hz : row a b f = 0 := by simp [f, row_power, hab]
  rw [hz, mixed_zero] at h
  have e := eq_neg_of_add_eq_zero_left h.symm
  have hσb : σ b = a := by simp [σ, ht]
  change term K n (insert b s) σ = _
  rw [term, term, mixed_insert hb, hσb, ← value_row, e, map_neg]
  simp [σ, Perm.sign_swap hab.symm, f]

end CatLib.Frobenius.Cayley
