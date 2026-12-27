/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:09:54 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralForm.PowerMap
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Pairing an integer matrix with a matrix of weights

The multiplicative pairing is the product of all entries raised to the
indicated powers. Pulling back the exponent matrix by `P` is adjoint to
pushing forward the weights in the two variables.
-/

@[expose] public section
namespace Matrix
open Finset
variable {ι κ G : Type*} [Fintype ι] [Fintype κ] [CommGroup G]

/-- Entrywise pairing, with the first matrix giving the exponents. -/
def powerPair (A : Matrix ι ι ℤ) (B : Matrix ι ι G) : G :=
  ∏ i, ∏ j, B i j ^ A i j

/-- Change both sets of arguments of a multiplicative pairing. -/
def powerPush (P : Matrix ι κ ℤ) (B : Matrix κ κ G) : Matrix ι ι G :=
  of fun i j => ∏ u, ∏ v, B u v ^ (P i u * P j v)

/-- An integral congruence acts contravariantly on the exponents. -/
theorem powerPair_congr (A : Matrix ι ι ℤ) (P : Matrix ι κ ℤ) (B : Matrix κ κ G) :
    (Pᵀ * A * P).powerPair B = A.powerPair (P.powerPush B) := by
  apply Additive.ofMul.injective
  simp only [powerPair, powerPush, of_apply, ofMul_prod, ofMul_zpow, mul_apply, transpose_apply,
    sum_mul, sum_smul, smul_sum]
  calc
    _ = ∑ u, ∑ i, ∑ j, ∑ v, (P j u * A j i * P i v) • Additive.ofMul (B u v) := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      refine sum_congr rfl (fun j _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_)
      rw [← mul_smul, mul_comm (P j u), mul_assoc]

/-- Diagonal and upper-triangular form of the pairing. -/
theorem powerPair_upper [LinearOrder ι] {A : Matrix ι ι ℤ} (ha : A.IsSymm) (B : Matrix ι ι G) :
    A.powerPair B = ∏ i, (B i i ^ A i i *
      ∏ j ∈ univ.filter (i < ·), (B i j * B j i) ^ A i j) := by
  let u (i j : ι) := if i < j then B i j ^ A i j else 1
  let v (i j : ι) := if i < j then B j i ^ A i j else 1
  have h (i j : ι) : B i j ^ A i j =
      (if i = j then B i i ^ A i i else 1) * (u i j * v j i) := by
    rcases lt_trichotomy i j with hij|rfl|hij
    · simp [u, v, hij, hij.ne, hij.not_gt]
    · simp [u, v]
    · simp [u, v, hij, hij.ne', hij.not_gt, ha.apply i j]
  calc
    _ = ∏ i, ∏ j, (if i = j then B i i ^ A i i else 1) * (u i j * v j i) :=
      prod_congr rfl (fun i _ => prod_congr rfl fun j _ => h i j)
    _ = _ := by
      simp only [prod_mul_distrib, prod_ite_eq, mem_univ, ite_true]
      rw [prod_comm (f := fun i j => v j i)]
      simp only [u, v, mul_zpow, prod_mul_distrib, prod_filter]

end Matrix
