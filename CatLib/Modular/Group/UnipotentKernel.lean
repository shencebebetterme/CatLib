/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:41:47 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.LinearCombination

/-! # Constraints on unipotent periods from a single kernel element
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open Matrix SpecialLinearGroup
open scoped MatrixGroups

variable {R H : Type*} [CommRing R] [Group H]

/-- Over a finite monoid a positive power of every element is idempotent. -/
theorem _root_.Finite.exists_idempotent_pow {M : Type*} [Monoid M] [Finite M] (u : M) :
    ∃ n : ℕ, 0 < n ∧ u ^ n * u ^ n = u ^ n := by
  obtain ⟨i,j,hij,he⟩ : ∃ i j : ℕ, i < j ∧ u ^ j = u ^ i := by
    obtain ⟨i,j,hn,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => u ^ n)
    rcases hn.lt_or_gt with hl | hl
    · exact ⟨i,j,hl,h.symm⟩
    · exact ⟨j,i,hl,h⟩
  have step (m : ℕ) (hm : i ≤ m) : u ^ m * u ^ (j-i) = u ^ m := by
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le, he]
  let n := (j-i)*(i+1)
  have hn : i+1 ≤ n := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hij)
  refine ⟨n,by omega,?_⟩
  have h (k : ℕ) : u ^ n * (u ^ (j-i)) ^ k = u ^ n := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, step n (by omega)]
  exact (pow_mul u (j-i) (i+1)).symm ▸ h (i+1)

private def along (g : SL(2,R)) (x : R) := g * upper x * g⁻¹

private theorem along_entries (g : SL(2,R)) (x : R) :
    (along g x : Matrix (Fin 2) (Fin 2) R) =
      !![1 - g 0 0 * g 1 0 * x, g 0 0 ^ 2 * x;
         -g 1 0 ^ 2 * x, 1 + g 0 0 * g 1 0 * x] := by
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  unfold along
  rw [coe_mul, coe_mul, coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two]
    <;> first | ring1 | linear_combination hd

/-- A product of three transvections with a triangular result. -/
private theorem triangular (g : SL(2,R)) (x r y : R)
    (he : x + y * (1 + r * g 1 0 ^ 2 * x) = 0) :
    let B := along g x * upper (-r) * along g y
    B 1 0 = 0 ∧ B 1 1 = 1 + r * g 1 0 ^ 2 * x := by
  dsimp only
  rw [coe_mul, coe_mul, along_entries, along_entries]
  simp [upper,Matrix.mul_apply,Fin.sum_univ_two]
  constructor
  · linear_combination -g 1 0 ^ 2 * he
  · linear_combination g 0 0 * g 1 0 * he

private theorem upper_triangle (B : SL(2,R)) (h : B 1 0 = 0) :
    upper 1 * B = B * upper (B 1 1 ^ 2) := by
  have hd := B.property
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hd
  apply Subtype.ext
  rw [coe_mul, coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two, h]
  linear_combination -B 1 1 * hd

/-- Each unipotent commuting with the image of a triangular matrix
has a period dictated by the square of the diagonal. -/
private theorem upper_eq_of_triangular (φ : SL(2,R) →* H) (B : SL(2,R))
    (h : B 1 0 = 0) (hc : Commute (φ B) (φ (upper 1))) :
    φ (upper (B 1 1 ^ 2)) = φ (upper 1) := by
  have hm := congrArg φ (upper_triangle B h)
  rw [map_mul, map_mul, ← hc.eq] at hm
  exact (mul_left_cancel hm).symm

private theorem commute_upper (x y : R) : Commute (upper x) (upper y) := by
  apply Subtype.ext
  rw [coe_mul,coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- A kernel element with lower left entry c forces a relation for
every parameter on which the coefficient 1 + r c² is a unit. An
idempotent power selects exactly those factors of a finite ring. -/
theorem upper_eq_of_kernel [Finite R] (φ : SL(2,R) →* H)
    {g : SL(2,R)} (hg : φ g = 1) (r : R) :
    let u := 1 + r * g 1 0 ^ 2
    ∃ n : ℕ, φ (upper (1 + (u^2 - 1) * u^n)) = φ (upper 1) := by
  let u := 1 + r * g 1 0 ^ 2
  obtain ⟨n,hn,he⟩ := Finite.exists_idempotent_pow u
  let x := u^n
  let y := -(u^(n-1)*x)
  have hy : y * u = -x := by
    unfold y
    rw [neg_mul, mul_right_comm, ← pow_succ, Nat.sub_add_cancel hn]
    exact congrArg Neg.neg he
  have hyx : y * x = y := by
    unfold y
    rw [neg_mul,mul_assoc, show x*x=x from he]
  have heq : x + y * (1 + r * g 1 0 ^ 2 * x) = 0 := by
    unfold u at hy
    linear_combination hy + r * g 1 0 ^ 2 * hyx
  obtain ⟨hc,hd⟩ := triangular g x r y heq
  have ht := upper_eq_of_triangular φ _ hc (by
    simp only [along,map_mul,map_inv,hg,inv_one,one_mul,mul_one]
    simpa only [map_mul] using (((commute_upper x 1).mul_left (commute_upper (-r) 1)).mul_left
      (commute_upper y 1)).map φ)
  rw [hd] at ht
  refine ⟨n, ?_⟩
  convert ht using 3
  change 1 + (u ^ 2 - 1) * x = _
  unfold u
  linear_combination -(r * g 1 0 ^ 2)^2 * he

end CatLib.CongruenceProjection
