/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:07:44 +08:00
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Equiv.Defs

/-! # Integer matrices on tuples of elements of an abelian group

A row of exponents gives a monomial. Matrix multiplication corresponds
to substitution and an invertible change of generators acts by an
equivalence, including for groups with torsion.
-/

@[expose] public section
namespace Matrix
variable {ι κ ν G H : Type*} [Fintype κ] [Fintype ν]
  [CommGroup G] [CommGroup H]

/-- Action of an integer matrix on a multiplicative abelian group. -/
def powerMap (A : Matrix ι κ ℤ) : (κ → G) →* (ι → G) where
  toFun x i := ∏ j, x j ^ A i j
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_zpow, Finset.prod_mul_distrib]

theorem powerMap_apply (A : Matrix ι κ ℤ) (x : κ → G) (i : ι) :
    A.powerMap x i = ∏ j, x j ^ A i j := rfl

theorem powerMap_natural (A : Matrix ι κ ℤ) (f : G →* H) (x : κ → G) :
    f ∘ A.powerMap x = A.powerMap (f ∘ x) := by
  funext i
  simp only [powerMap_apply, Function.comp_apply, map_prod, map_zpow]

theorem powerMap_additive (A : Matrix ι κ ℤ) (x : κ → G) (i : ι) :
    Additive.ofMul (A.powerMap x i) = ∑ j, A i j • Additive.ofMul (x j) := by
  simp only [powerMap_apply, ofMul_prod, ofMul_zpow]

theorem powerMap_mul (A : Matrix ι κ ℤ) (B : Matrix κ ν ℤ) (x : ν → G) :
    (A * B).powerMap x = A.powerMap (B.powerMap x) := by
  funext i
  apply Additive.ofMul.injective
  simp only [powerMap_additive, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- On powers of a fixed element the exponents transform by ordinary multiplication. -/
theorem powerMap_powers (A : Matrix ι κ ℤ) (x : κ → ℤ) (c : G) (i : ι) :
    A.powerMap (fun j => c ^ x j) i = c ^ (A *ᵥ x) i := by
  apply Additive.ofMul.injective
  simp only [powerMap_additive, ofMul_zpow, mulVec, dotProduct, Finset.sum_smul, mul_smul]

variable [Fintype ι]

@[simp] theorem powerMap_one [DecidableEq ι] (x : ι → G) :
    (1 : Matrix ι ι ℤ).powerMap x = x := by
  funext i
  simp [powerMap_apply, one_apply]

/-- A change of generators acts invertibly on values in any abelian group. -/
def powerEquiv [DecidableEq ι] [DecidableEq κ] {P : Matrix ι κ ℤ} {Q : Matrix κ ι ℤ}
    (hp : P * Q = 1) (hq : Q * P = 1) : (κ → G) ≃* (ι → G) :=
  { toFun := P.powerMap
    map_mul' := map_mul _
    invFun := Q.powerMap
    left_inv := fun x => by rw [← powerMap_mul, hq, powerMap_one]
    right_inv := fun x => by rw [← powerMap_mul, hp, powerMap_one] }

end Matrix
