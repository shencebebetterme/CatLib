/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:34:44 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.WeylCharacter
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.BigOperators.Intervals

/-! # The integral rank-one character ring and the Clebsch–Gordan rule -/

@[expose] public section
namespace CatLib.LieTheory.RankOne
open LaurentPolynomial
noncomputable section

local notation "R" => LaurentPolynomial ℤ
local notation "D" => (T 1 - T (-1) : R)

/-- Formal character of the string with highest weight `n`. -/
def string (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n+1), (T 1 : R) ^ i * (T (-1)) ^ (n-i)

private theorem nz : D ≠ 0 := by
  intro h
  have := congrArg (fun f : R => f.coeff 1) h
  simp at this

/-- The Weyl numerator contains only the two shifted extremal weights. -/
theorem numerator (n : ℕ) : string n * D = T ((n:ℤ)+1) - T (-((n:ℤ)+1)) := by
  let x : Rˣ := ⟨T 1, T (-1), by rw [← T_add]; exact T_zero, by rw [← T_add]; exact T_zero⟩
  have h := slTwo_character_identity n x
  change string n * D = T 1 ^ (n+1) - T (-1) ^ (n+1) at h
  simpa only [T_pow, Nat.cast_add, Nat.cast_one, mul_one, mul_neg] using h

/-- The two opposite weights in each string occur with the same multiplicity. -/
theorem invert_string (n : ℕ) : invert (string n) = string n := by
  apply mul_right_cancel₀ nz
  have h := congrArg invert (numerator n)
  rw [map_mul, map_sub, invert_T, invert_T, neg_neg, map_sub, invert_T, invert_T, neg_neg,
    ← neg_sub, mul_neg, ← neg_sub (T ((n:ℤ)+1)) (T (-((n:ℤ)+1))), neg_inj] at h
  exact h.trans (numerator n).symm

/-- `a n` is the signed multiplicity of the simple of highest weight `n`. -/
def expansion (a : ℕ →₀ ℤ) : R := ∑ n ∈ a.support, a n • string n

/-- Successive differences of weight multiplicities recover the simple multiplicities. -/
theorem expansion_coeff (a : ℕ →₀ ℤ) (n : ℕ) :
    (expansion a * D).coeff ((n:ℤ)+1) = a n := by
  simp only [expansion, Finset.sum_mul, smul_mul_assoc, numerator, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply]
  have h (m : ℕ) : -((m:ℤ)+1) ≠ n+1 := by omega
  simp only [ite_eq_right (h _), sub_zero]
  simp [mul_ite, Finsupp.mem_support_iff]
  exact Eq.symm

private theorem anti_ext {p q : R} (hp : invert p = -p) (hq : invert q = -q)
    (h : ∀ n : ℕ, p.coeff ((n:ℤ)+1) = q.coeff ((n:ℤ)+1)) : p = q := by
  have neg (f : R) (hf : invert f = -f) (x : ℤ) : f.coeff (-x) = -f.coeff x := by
    simpa using congrArg (fun r : R => r.coeff x) hf
  apply LaurentPolynomial.ext
  intro z
  rcases lt_trichotomy z 0 with l|e|g
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = -((n:ℤ)+1) := ⟨(-z-1).toNat, by omega⟩
    rw [neg p hp, neg q hq, h]
  · subst z
    have u := neg p hp 0
    have v := neg q hq 0
    rw [neg_zero] at u v
    omega
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = (n:ℤ)+1 := ⟨(z-1).toNat, by omega⟩
    exact h n

/-- The integral strings are a basis of the inversion invariants. No division
by two is needed, even at weight zero. -/
theorem character_ring (p : R) :
    invert p = p ↔ ∃! a : ℕ →₀ ℤ, expansion a = p := by
  have inv (a : ℕ →₀ ℤ) : invert (expansion a) = expansion a := by
    simp [expansion, invert_string]
  constructor
  · intro hp
    let a := Finsupp.comapDomain (fun n : ℕ => (n:ℤ)+1) (p * D).coeff
      (by intro i _ j _ h; simpa using h)
    refine ⟨a, ?_, ?_⟩
    · apply mul_right_cancel₀ nz
      apply anti_ext
      · rw [map_mul, inv, map_sub, invert_T, invert_T, neg_neg, ← neg_sub, mul_neg]
      · rw [map_mul, hp, map_sub, invert_T, invert_T, neg_neg, ← neg_sub, mul_neg]
      · exact expansion_coeff a
    · intro b hb
      ext n
      rw [← expansion_coeff b n, hb]
      rfl
  · rintro ⟨a, rfl, _⟩
    exact inv a

/-- The tensor product character for `m ≤ n` has exactly the strings from
`n - m` through `m + n` in steps of two, each once. -/
theorem clebsch_gordan {m n : ℕ} (h : m ≤ n) :
    string m * string n = ∑ i ∈ Finset.range (m+1), string (n-m+2*i) := by
  apply mul_right_cancel₀ nz
  rw [mul_assoc, numerator, Finset.sum_mul]
  simp_rw [numerator]
  rw [Finset.sum_sub_distrib, mul_sub, string, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [T_pow, T_pow, ← T_add, ← T_add]
    congr 1
    simp only [Finset.mem_range] at hi
    omega
  · rw [← Finset.sum_range_reflect (fun i => (T (-(((n-m+2*i:ℕ):ℤ)+1)) : R)) (m+1)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [T_pow, T_pow, ← T_add, ← T_add]
    congr 1
    simp only [Finset.mem_range] at hi
    omega

end
end CatLib.LieTheory.RankOne
