/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:43:56 +08:00
-/
module

public import CatLib.Modular.AlgebraicGaussSums

/-! # Signed higher Gauss sums over the ground field

The zeroth sum is the global ribbon dimension. The exponents ±1
recover the two usual Gauss sums in CatLib's twist convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory
open scoped Classical
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "I" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "t" => twistScalar k r

/-- The Gauss sum with arbitrary signed twist exponent. -/
def integerGaussSumOver (n : ℤ) : k := ∑ i : I, d i ^ 2 * t i ^ n

omit [IsAlgClosed k] in
@[simp] theorem integerGaussSumOver_zero :
    integerGaussSumOver k r 0 = ∑ i : I, d i ^ 2 := by
  simp only [integerGaussSumOver, zpow_zero, mul_one]

@[simp] theorem integerGaussSumOver_one :
    integerGaussSumOver k r 1 = positiveGaussSum k r := by
  change _ = ∑ i : I, t i * d i ^ 2
  exact Finset.sum_congr rfl fun i _ => by rw [zpow_one, mul_comm]

omit [IsAlgClosed k] in
@[simp] theorem integerGaussSumOver_neg_one :
    integerGaussSumOver k r (-1) = negativeGaussSum k r :=
  Finset.sum_congr rfl fun i _ => by rw [zpow_neg_one, mul_comm]

omit [IsAlgClosed k] in
/-- The two Gauss sums defined on twists are exactly the signed sums at ±1. -/
theorem gaussSum_eq_integerGaussSumOver (ε : ℤˣ) :
    TensorCategory.gaussSum k r.θ ε = integerGaussSumOver k r ε := by
  rw [(r.premodular k).gaussSum_eq_sum k]
  exact Finset.sum_congr rfl fun i _ => by rw [ribbonScalarDim_rep, mul_comm]

theorem gaussSum_eq_positive : TensorCategory.gaussSum k r.θ 1 = positiveGaussSum k r :=
  (gaussSum_eq_integerGaussSumOver k r 1).trans (integerGaussSumOver_one k r)

theorem gaussSum_eq_negative : TensorCategory.gaussSum k r.θ (-1) = negativeGaussSum k r :=
  (gaussSum_eq_integerGaussSumOver k r (-1)).trans (integerGaussSumOver_neg_one k r)

theorem integerGaussSumOver_periodic {m : ℕ} (h : ∀ i : I, t i ^ m = 1) :
    Function.Periodic (integerGaussSumOver k r) (m : ℤ) := by
  intro n
  exact Finset.sum_congr rfl fun i _ => by
    rw [zpow_add₀ (show t i ≠ 0 from (Vafa.twistUnit k r i).ne_zero), zpow_natCast, h, mul_one]

omit [IsAlgClosed k] in
/-- Any subfield containing the twists and squared dimensions contains
all signed sums. -/
theorem integerGaussSumOver_mem (K : Subfield k) (ht : ∀ i, t i ∈ K)
    (hd : ∀ i, d i ^ 2 ∈ K) (n : ℤ) : integerGaussSumOver k r n ∈ K :=
  K.sum_mem fun i _ => K.mul_mem (hd i) (K.zpow_mem (ht i) n)

end CatLib.FusionCenter
