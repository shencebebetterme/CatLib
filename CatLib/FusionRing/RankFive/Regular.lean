/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:21:51 +08:00
-/
module

public import CatLib.FusionRing.RankFive.Traces

/-! # Regular trace in rank five

Suppose there is a nonvanishing character constant on pairs of dual
basis vectors. In the noncommutative case all character values are
integers. Write f for the sum of their squares. Evaluating the trace
relation on the regular element shows that the regular trace on a
nonunit vector is its character value times (f − 5)/(f − 1). Integrality
then forces f = 5 and the trace vanishes on all four vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralTraceBasis
open Finset
open scoped Classical
variable {I A : Type*} [Ring A] [Fintype I] (B : IntegralTraceBasis I A)
local notation "b" => B.basis
local notation "u" => B.unit

def regularTrace : A →ₗ[ℤ] ℤ :=
  (Matrix.traceLinearMap I ℤ ℤ).comp (Algebra.leftMulMatrix B.basis).toLinearMap

theorem regularTrace_apply (x : A) :
    B.regularTrace x = ∑ i, B.basis.repr (x * b i) i := by
  change (Algebra.leftMulMatrix B.basis x).trace = _
  simp only [Matrix.trace,Matrix.diag_apply,Algebra.leftMulMatrix_apply,
    LinearMap.toMatrix_apply]
  rfl

theorem regularTrace_mul (x y : A) :
    B.regularTrace (x * y) = B.regularTrace (y * x) := by
  change (Algebra.leftMulMatrix B.basis (x * y)).trace =
    (Algebra.leftMulMatrix B.basis (y * x)).trace
  rw [map_mul,map_mul,Matrix.trace_mul_comm]

theorem regularTrace_one : B.regularTrace 1 = Fintype.card I := by
  change (Algebra.leftMulMatrix B.basis 1).trace = _
  rw [map_one,Matrix.trace_one]

variable (χ : A →+* ℂ) (dual : ∀ i, χ (B.basis (B.dual i)) = χ (B.basis i))
    (d : I → ℤ) (hd : ∀ i, (d i : ℂ) = χ (B.basis i))
local notation "w" => (∑ i, d i • b i)

include hd dual in
theorem weighted_coord (x : A) :
    (B.basis.repr ((w) * x) u : ℂ) = χ x := by
  have eq (i : I) : (B.basis.repr ((w) * b i) u : ℂ) = χ (b i) := by
    have h := B.coord (w) (B.dual i)
    rw [B.invol] at h
    rw [h]
    simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
      B.basis.repr_self_apply,smul_eq_mul]
    simp [mul_ite,hd,dual]
  rw [← B.basis.sum_repr x,mul_sum,map_sum,Finsupp.finsetSum_apply,Int.cast_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_smul_comm,map_smul,Finsupp.smul_apply,smul_eq_mul,Int.cast_mul,
    map_zsmul,zsmul_eq_mul,eq]

include hd dual in
theorem weighted_trace :
    B.regularTrace (w) = ∑ i, d i ^ 2 := by
  rw [B.regularTrace_apply]
  apply sum_congr rfl
  intro i _
  apply Int.cast_injective (α := ℂ)
  rw [← B.coord,mul_assoc,B.weighted_coord χ dual d hd,map_mul,dual,
    Int.cast_pow,hd,pow_two]


variable (nz : ∀ i, χ (B.basis i) ≠ 0)
    (rank : Fintype.card I = 5) (bad : ¬ IsMulCommutative A)
include hd dual nz rank bad in
theorem trace_difference (i : I) (ne : i ≠ u) :
    ((∑ j, d j ^ 2) - 1) * (d i - B.regularTrace (b i)) = 4 * d i := by
  let T : A →+ ℂ := (Int.castRingHom ℂ).toAddMonoidHom.comp B.regularTrace.toAddMonoidHom
  have tm : ∀ x y, T (x * y) = T (y * x) := fun x y =>
    congrArg ((↑) : ℤ → ℂ) (B.regularTrace_mul x y)
  have total : χ (w) = ((∑ j, d j ^ 2 : ℤ) : ℂ) := by
    rw [map_sum,Int.cast_sum]
    exact sum_congr rfl fun j _ => by rw [map_zsmul,zsmul_eq_mul,Int.cast_pow,hd,sq]
  have unit : B.basis.repr (w) u = 1 := by
    have du : d u = 1 := Int.cast_injective (α := ℂ) (by rw [hd,B.one,map_one,Int.cast_one])
    simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,
      B.basis.repr_self_apply,smul_eq_mul]
    simp [mul_ite,du]
  have e := B.trace_formula χ nz rank bad T tm ne (w)
  change (B.regularTrace (w) : ℂ) * _ = χ (w) * (B.regularTrace (b i) : ℂ) +
    _ * ((B.regularTrace 1 : ℂ) * _ - (B.regularTrace (b i) : ℂ)) at e
  rw [unit,B.weighted_trace χ dual d hd,B.regularTrace_one,rank,total,← hd i,
    Int.cast_one] at e
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul,Int.cast_sub,Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat]
  norm_num only [Nat.cast_ofNat,one_mul] at e
  linear_combination e


include hd dual nz rank bad in
theorem trace_zero (pos : ∀ i, 0 < d i) (j : I) (hj : j ≠ u) :
    B.regularTrace (b j) = 0 := by
  let f := (∑ i, d i ^ 2) - 1
  let S := univ.erase u
  have card : S.card = 4 := by simp [S,rank]
  have eq : f = ∑ i ∈ S, d i ^ 2 := by
    have one : d u = 1 := Int.cast_injective (α := ℂ) (by rw [hd,B.one,map_one,Int.cast_one])
    unfold f
    rw [← add_sum_erase _ _ (mem_univ u),one,one_pow]
    exact add_sub_cancel_left _ _
  obtain ⟨i,hi,small⟩ := exists_min_image S d (card_pos.mp (by omega))
  have lo : 4 * d i ^ 2 ≤ f := calc
    _ = ∑ _ ∈ S, d i ^ 2 := by simp [card]
    _ ≤ _ := eq ▸ sum_le_sum fun a ha => pow_le_pow_left₀ (pos i).le (small a ha) _
  have p := pos i
  have hi' : i ≠ u := (mem_erase.mp hi).1
  have dv : f ∣ 4 * d i :=
    ⟨_, (B.trace_difference χ dual d hd nz rank bad i hi').symm⟩
  have up := Int.le_of_dvd (show 0 < 4 * d i by omega) dv
  have h : f = 4 := by nlinarith
  have c := B.trace_difference χ dual d hd nz rank bad j hj
  rw [show _ - 1 = (4 : ℤ) from h] at c
  omega

end CatLib.IntegralTraceBasis
