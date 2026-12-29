/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:08:08 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Standard

/-! # The linear pentagons on the tensor cube

We take the entries in the pentagons with one invertible input, solving
for one new entry at a time. All parameters on the right are entries of
the original matrix, so no division by an unknown coefficient is needed.
The block shape is equivalent to that of Hagge and Hong, §4.5.
-/

@[expose] public section
namespace CatLib.EvenE6.Coordinates
open Matrix
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
variable {s : Coordinates} {b : ℂ} (P : s.Pentagon) (h : s.Small b)
include P h

private theorem cube_unit_and_sign :
    s.E 0 1 = -(b * s.D 0 0) ∧
    s.D 1 1 = -(b * s.D 0 0) ∧
    s.E 1 0 = s.D 0 0 ∧
    s.D 0 1 = s.D 0 0 ∧
    s.E 0 0 = b * s.D 0 0 ∧
    s.D 1 0 = b * s.D 0 0 ∧
    s.E 1 1 = s.D 0 0 := by
  have e01 : s.E 0 1 = -(b * s.D 0 0) := by
    have q : s.D 0 0 * s.xxy₁ * s.B 0 1 + (s.D 0 1 * s.xxy₁ * s.B 1 1 + 0) =
      s.xxy₁ * s.E 0 1 * 1 + 0 :=
      P 2 2 2 1 1 2 0 2 2 0 0 0 0 1 0
    rw [h.skew,h.xxy₁] at q
    simp [third] at q
    linear_combination -q
  have d11 : s.D 1 1 = -(b * s.D 0 0) := by
    have q : s.F 1 0 * s.yxx₀ * s.E 0 1 + (s.F 1 1 * s.yxx₀ * s.E 1 1 + 0) =
      s.D 1 1 * s.yxx₀ * 1 + 0 :=
      P 1 2 2 2 0 2 2 2 1 0 1 0 1 0 0
    rw [h.flip,h.yxx₀,e01] at q
    simp [swapMatrix] at q
    linear_combination -q
  have e10 : s.E 1 0 = s.D 0 0 := by
    have q : s.F 0 0 * s.yxx₀ * s.E 0 0 + (s.F 0 1 * s.yxx₀ * s.E 1 0 + 0) =
      s.D 0 0 * s.yxx₀ * 1 + 0 :=
      P 1 2 2 2 0 2 2 2 1 0 0 0 0 0 0
    rw [h.flip,h.yxx₀] at q
    simp [swapMatrix] at q
    linear_combination q
  have d01 : s.D 0 1 = s.D 0 0 := by
    have q : s.A 0 0 * s.D 0 0 * s.F 0 0 + (
      s.A 0 0 * s.D 0 1 * s.F 1 0 + (
      s.A 0 1 * s.D 1 0 * s.F 0 0 + (s.A 0 1 * s.D 1 1 * s.F 1 0 + 0))) = s.D 0 0 * s.xyx₀ * 1 + 0 :=
      P 2 1 2 2 0 2 2 2 2 0 0 0 0 0 0
    rw [h.diagonal,h.flip,h.xyx₀] at q
    simp [signMatrix,swapMatrix] at q
    linear_combination q
  have e00 : s.E 0 0 = b * s.D 0 0 := by
    have q : s.D 0 0 * s.xxy₁ * s.B 0 0 + (s.D 0 1 * s.xxy₁ * s.B 1 0 + 0) =
      s.xxy₁ * s.E 0 0 * 1 + 0 :=
      P 2 2 2 1 1 2 0 2 2 0 0 0 0 0 0
    rw [h.skew,h.xxy₁,d01] at q
    simp [third] at q
    linear_combination -q
  have d10 : s.D 1 0 = b * s.D 0 0 := by
    have q : s.F 1 0 * s.yxx₀ * s.E 0 0 + (s.F 1 1 * s.yxx₀ * s.E 1 0 + 0) =
      s.D 1 0 * s.yxx₀ * 1 + 0 :=
      P 1 2 2 2 0 2 2 2 1 0 1 0 0 0 0
    rw [h.flip,h.yxx₀,e00] at q
    simp [swapMatrix] at q
    linear_combination -q
  have e11 : s.E 1 1 = s.D 0 0 := by
    have q : s.F 0 0 * s.yxx₀ * s.E 0 1 + (s.F 0 1 * s.yxx₀ * s.E 1 1 + 0) =
      s.D 0 1 * s.yxx₀ * 1 + 0 :=
      P 1 2 2 2 0 2 2 2 1 0 0 0 1 0 0
    rw [h.flip,h.yxx₀,d01] at q
    simp [swapMatrix] at q
    linear_combination q
  exact ⟨e01,d11,e10,d01,e00,d10,e11⟩

private theorem first_rows :
    s.M 0 1 = s.M 0 0 ∧
    s.M 1 0 = s.M 0 0 ∧
    s.M 1 1 = -s.M 0 0 ∧
    s.M 1 2 = s.M 0 2 ∧
    s.M 0 3 = s.M 0 2 ∧
    s.M 1 3 = s.M 0 2 ∧
    s.M 0 4 = s.M 0 2 ∧
    s.M 1 4 = -s.M 0 2 ∧
    s.M 0 5 = -s.M 0 2 ∧
    s.M 1 5 = s.M 0 2 := by
  have m01 : s.M 0 1 = s.M 0 0 := by
    have q : s.xyx₀ * s.M 0 0 * s.yxx₀ + 0 = s.M 0 1 * s.xyy * 1 + 0 :=
      P 2 1 2 2 2 2 0 1 0 0 0 0 0 0 0
    rw [h.yxx₀,h.xyy,h.xyx₀] at q
    simp only [mul_one,one_mul,add_zero] at q
    linear_combination -q
  have m10 : s.M 1 0 = s.M 0 0 := by
    have q : s.yxx₀ * s.yyx * s.M 1 0 + 0 = s.M 0 0 * 1 * 1 + 0 :=
      P 1 2 2 2 2 2 0 0 2 0 0 0 0 0 0
    rw [h.yyx,h.yxx₀] at q
    simp only [mul_one,one_mul,add_zero] at q
    linear_combination q
  have m11 : s.M 1 1 = -s.M 0 0 := by
    have q : s.yxx₀ * s.yyx * s.M 1 1 + 0 = s.M 0 1 * s.yxy * 1 + 0 :=
      P 1 2 2 2 2 2 0 1 2 0 0 0 0 0 0
    rw [h.yyx,h.sign,h.yxx₀,m01] at q
    simp only [mul_one,one_mul,add_zero] at q
    linear_combination q
  have m12 : s.M 1 2 = s.M 0 2 := by
    have q : s.xxy₀ * s.M 0 2 * s.A 0 0 + (s.xxy₀ * s.M 0 4 * s.A 1 0 + 0) =
      s.yyx * s.M 1 2 * 1 + 0 :=
      P 2 2 1 2 2 1 0 2 2 0 0 0 0 0 0
    rw [h.diagonal,h.yyx,h.xxy₀] at q
    simp [signMatrix] at q
    linear_combination -q
  have m03 : s.M 0 3 = s.M 0 2 := by
    have q : s.yxx₀ * s.yyx * s.M 1 2 + 0 = s.M 0 2 * s.F 0 0 * 1 + (s.M 0 3 * s.F 1 0 * 1 + 0) :=
      P 1 2 2 2 2 2 0 2 2 0 0 0 0 0 0
    rw [h.flip,h.yyx,h.yxx₀,m12] at q
    simp [swapMatrix] at q
    linear_combination -q
  have m13 : s.M 1 3 = s.M 0 2 := by
    have q : s.yxx₀ * s.yyx * s.M 1 3 + 0 = s.M 0 2 * s.F 0 1 * 1 + (s.M 0 3 * s.F 1 1 * 1 + 0) :=
      P 1 2 2 2 2 2 0 2 2 0 0 0 0 1 0
    rw [h.flip,h.yyx,h.yxx₀] at q
    simp [swapMatrix] at q
    linear_combination q
  have m04 : s.M 0 4 = s.M 0 2 := by
    have q : s.xyx₀ * s.M 0 2 * s.F 0 0 + (s.xyx₀ * s.M 0 4 * s.F 1 0 + 0) =
      s.M 0 2 * s.A 0 0 * 1 + (s.M 0 3 * s.A 1 0 * 1 + 0) :=
      P 2 1 2 2 2 2 0 2 2 0 0 0 0 0 0
    rw [h.diagonal,h.flip,h.xyx₀] at q
    simp [signMatrix,swapMatrix] at q
    linear_combination q
  have m14 : s.M 1 4 = -s.M 0 2 := by
    have q : s.xxy₀ * s.M 0 2 * s.A 0 1 + (s.xxy₀ * s.M 0 4 * s.A 1 1 + 0) =
      s.yyx * s.M 1 4 * 1 + 0 :=
      P 2 2 1 2 2 1 0 2 2 0 0 0 0 1 0
    rw [h.diagonal,h.yyx,h.xxy₀,m04] at q
    simp [signMatrix] at q
    linear_combination -q
  have m05 : s.M 0 5 = -s.M 0 2 := by
    have q : s.yxx₀ * s.yyx * s.M 1 4 + 0 = s.M 0 4 * s.F 0 0 * 1 + (s.M 0 5 * s.F 1 0 * 1 + 0) :=
      P 1 2 2 2 2 2 0 2 2 0 0 0 1 0 0
    rw [h.flip,h.yyx,h.yxx₀,m14] at q
    simp [swapMatrix] at q
    linear_combination -q
  have m15 : s.M 1 5 = s.M 0 2 := by
    have q : s.yxx₀ * s.yyx * s.M 1 5 + 0 = s.M 0 4 * s.F 0 1 * 1 + (s.M 0 5 * s.F 1 1 * 1 + 0) :=
      P 1 2 2 2 2 2 0 2 2 0 0 0 1 1 0
    rw [h.flip,h.yyx,h.yxx₀,m04] at q
    simp [swapMatrix] at q
    linear_combination q
  exact ⟨m01,m10,m11,m12,m03,m13,m04,m14,m05,m15⟩

private theorem first_columns :
    s.M 2 1 = s.M 2 0 ∧
    s.M 3 0 = b * s.M 2 0 ∧
    s.M 3 1 = b * s.M 2 0 ∧
    s.M 4 0 = b * s.M 2 0 ∧
    s.M 4 1 = -(b * s.M 2 0) ∧
    s.M 5 0 = s.M 2 0 ∧
    s.M 5 1 = -s.M 2 0 := by
  have m21 : s.M 2 1 = s.M 2 0 := by
    have q : s.A 0 0 * s.M 2 0 * s.yxx₀ + (s.A 0 1 * s.M 4 0 * s.yxx₀ + 0) =
      s.M 2 1 * s.xyy * 1 + 0 :=
      P 2 1 2 2 2 2 2 1 0 0 0 0 0 0 0
    rw [h.diagonal,h.yxx₀,h.xyy] at q
    simp [signMatrix] at q
    linear_combination -q
  have m30 : s.M 3 0 = b * s.M 2 0 := by
    have q : s.M 3 0 * 1 * s.xxy₁ + 0 = s.B 1 0 * s.M 2 1 * 1 + (s.B 1 1 * s.M 3 1 * 1 + 0) :=
      P 2 2 2 1 2 2 2 2 1 0 1 0 0 0 0
    rw [h.skew,h.xxy₁,m21] at q
    simp [third] at q
    linear_combination q
  have m31 : s.M 3 1 = b * s.M 2 0 := by
    have q : s.A 0 0 * s.M 3 0 * s.yxx₀ + (s.A 0 1 * s.M 5 0 * s.yxx₀ + 0) =
      s.M 3 1 * s.xyy * 1 + 0 :=
      P 2 1 2 2 2 2 2 1 0 0 0 1 0 0 0
    rw [h.diagonal,h.yxx₀,h.xyy,m30] at q
    simp [signMatrix] at q
    linear_combination -q
  have m40 : s.M 4 0 = b * s.M 2 0 := by
    have q : s.B 1 0 * s.M 2 0 * s.xyx₀ + (s.B 1 1 * s.M 4 0 * s.xyx₀ + 0) =
      s.A 0 0 * s.M 4 0 * 1 + (s.A 0 1 * s.M 5 0 * 1 + 0) :=
      P 2 2 1 2 2 2 2 2 0 1 0 0 0 0 0
    rw [h.diagonal,h.skew,h.xyx₀] at q
    simp [signMatrix,third] at q
    linear_combination -q
  have m41 : s.M 4 1 = -(b * s.M 2 0) := by
    have q : s.A 1 0 * s.M 2 0 * s.yxx₀ + (s.A 1 1 * s.M 4 0 * s.yxx₀ + 0) =
      s.M 4 1 * s.xyy * 1 + 0 :=
      P 2 1 2 2 2 2 2 1 0 0 1 0 0 0 0
    rw [h.diagonal,h.yxx₀,h.xyy,m40] at q
    simp [signMatrix] at q
    linear_combination -q
  have m50 : s.M 5 0 = s.M 2 0 := by
    have q : s.F 0 0 * s.F 0 0 * s.M 2 0 + (
      s.F 0 0 * s.F 0 1 * s.M 3 0 + (
      s.F 0 1 * s.F 0 0 * s.M 4 0 + (s.F 0 1 * s.F 0 1 * s.M 5 0 + 0))) = s.M 2 0 * 1 * 1 + 0 :=
      P 1 2 2 2 2 2 2 0 2 0 0 0 0 0 0
    rw [h.flip] at q
    simp [swapMatrix] at q
    linear_combination q
  have m51 : s.M 5 1 = -s.M 2 0 := by
    have q : s.A 1 0 * s.M 3 0 * s.yxx₀ + (s.A 1 1 * s.M 5 0 * s.yxx₀ + 0) =
      s.M 5 1 * s.xyy * 1 + 0 :=
      P 2 1 2 2 2 2 2 1 0 0 1 1 0 0 0
    rw [h.diagonal,h.yxx₀,h.xyy,m50] at q
    simp [signMatrix] at q
    linear_combination -q
  exact ⟨m21,m30,m31,m40,m41,m50,m51⟩

private theorem repeated :
    s.M 2 4 = s.M 2 2 ∧
    s.M 2 5 = -s.M 2 3 ∧
    s.M 3 2 = b * s.M 2 3 ∧
    s.M 3 3 = b * s.M 2 2 ∧
    s.M 3 4 = b * s.M 2 3 ∧
    s.M 3 5 = -(b * s.M 2 2) ∧
    s.M 4 2 = b * s.M 2 2 ∧
    s.M 4 3 = b * s.M 2 3 ∧
    s.M 4 4 = -(b * s.M 2 2) ∧
    s.M 4 5 = b * s.M 2 3 ∧
    s.M 5 2 = s.M 2 3 ∧
    s.M 5 3 = s.M 2 2 ∧
    s.M 5 4 = -s.M 2 3 ∧
    s.M 5 5 = s.M 2 2 := by
  have m24 : s.M 2 4 = s.M 2 2 := by
    have q : s.A 0 0 * s.M 2 2 * s.F 0 0 + (
      s.A 0 0 * s.M 2 4 * s.F 1 0 + (
      s.A 0 1 * s.M 4 2 * s.F 0 0 + (s.A 0 1 * s.M 4 4 * s.F 1 0 + 0))) =
      s.M 2 2 * s.A 0 0 * 1 + (s.M 2 3 * s.A 1 0 * 1 + 0) :=
      P 2 1 2 2 2 2 2 2 2 0 0 0 0 0 0
    rw [h.diagonal,h.flip] at q
    simp [signMatrix,swapMatrix] at q
    linear_combination q
  have m25 : s.M 2 5 = -s.M 2 3 := by
    have q : s.A 0 0 * s.M 2 3 * s.F 0 0 + (
      s.A 0 0 * s.M 2 5 * s.F 1 0 + (
      s.A 0 1 * s.M 4 3 * s.F 0 0 + (s.A 0 1 * s.M 4 5 * s.F 1 0 + 0))) =
      s.M 2 2 * s.A 0 1 * 1 + (s.M 2 3 * s.A 1 1 * 1 + 0) :=
      P 2 1 2 2 2 2 2 2 2 0 0 0 0 0 1
    rw [h.diagonal,h.flip] at q
    simp [signMatrix,swapMatrix] at q
    linear_combination q
  have m32 : s.M 3 2 = b * s.M 2 3 := by
    have q : s.M 3 2 * s.B 0 1 * s.B 0 1 + (
      s.M 3 3 * s.B 1 1 * s.B 0 1 + (
      s.M 3 4 * s.B 0 1 * s.B 1 1 + (s.M 3 5 * s.B 1 1 * s.B 1 1 + 0))) =
      s.B 1 0 * s.M 2 5 * 1 + (s.B 1 1 * s.M 3 5 * 1 + 0) :=
      P 2 2 2 1 2 2 2 2 2 0 1 0 0 1 1
    rw [h.skew,m25] at q
    simp [third] at q
    linear_combination -q + (s.M 3 2) * (h.square P)
  have m33 : s.M 3 3 = b * s.M 2 2 := by
    have q : s.M 3 2 * s.B 0 0 * s.B 0 1 + (
      s.M 3 3 * s.B 1 0 * s.B 0 1 + (
      s.M 3 4 * s.B 0 0 * s.B 1 1 + (s.M 3 5 * s.B 1 0 * s.B 1 1 + 0))) =
      s.B 1 0 * s.M 2 4 * 1 + (s.B 1 1 * s.M 3 4 * 1 + 0) :=
      P 2 2 2 1 2 2 2 2 2 0 1 0 0 1 0
    rw [h.skew,m24] at q
    simp [third] at q
    linear_combination q + (s.M 3 3) * (h.square P)
  have m34 : s.M 3 4 = b * s.M 2 3 := by
    have q : s.A 0 0 * s.M 3 2 * s.F 0 0 + (
      s.A 0 0 * s.M 3 4 * s.F 1 0 + (
      s.A 0 1 * s.M 5 2 * s.F 0 0 + (s.A 0 1 * s.M 5 4 * s.F 1 0 + 0))) =
      s.M 3 2 * s.A 0 0 * 1 + (s.M 3 3 * s.A 1 0 * 1 + 0) :=
      P 2 1 2 2 2 2 2 2 2 0 0 1 0 0 0
    rw [h.diagonal,h.flip,m32] at q
    simp [signMatrix,swapMatrix] at q
    linear_combination q
  have m35 : s.M 3 5 = -(b * s.M 2 2) := by
    have q : s.A 0 0 * s.M 3 3 * s.F 0 0 + (
      s.A 0 0 * s.M 3 5 * s.F 1 0 + (
      s.A 0 1 * s.M 5 3 * s.F 0 0 + (s.A 0 1 * s.M 5 5 * s.F 1 0 + 0))) =
      s.M 3 2 * s.A 0 1 * 1 + (s.M 3 3 * s.A 1 1 * 1 + 0) :=
      P 2 1 2 2 2 2 2 2 2 0 0 1 0 0 1
    rw [h.diagonal,h.flip,m33] at q
    simp [signMatrix,swapMatrix] at q
    linear_combination q
  have m42 : s.M 4 2 = b * s.M 2 2 := by
    have q : s.F 0 0 * s.F 1 0 * s.M 2 2 + (
      s.F 0 0 * s.F 1 1 * s.M 3 2 + (
      s.F 0 1 * s.F 1 0 * s.M 4 2 + (s.F 0 1 * s.F 1 1 * s.M 5 2 + 0))) =
      s.M 3 2 * s.F 0 0 * 1 + (s.M 3 3 * s.F 1 0 * 1 + 0) :=
      P 1 2 2 2 2 2 2 2 2 0 0 1 0 0 0
    rw [h.flip,m33] at q
    simp [swapMatrix] at q
    linear_combination q
  have m43 : s.M 4 3 = b * s.M 2 3 := by
    have q : s.F 0 0 * s.F 1 0 * s.M 2 3 + (
      s.F 0 0 * s.F 1 1 * s.M 3 3 + (
      s.F 0 1 * s.F 1 0 * s.M 4 3 + (s.F 0 1 * s.F 1 1 * s.M 5 3 + 0))) =
      s.M 3 2 * s.F 0 1 * 1 + (s.M 3 3 * s.F 1 1 * 1 + 0) :=
      P 1 2 2 2 2 2 2 2 2 0 0 1 0 1 0
    rw [h.flip,m32] at q
    simp [swapMatrix] at q
    linear_combination q
  have m44 : s.M 4 4 = -(b * s.M 2 2) := by
    have q : s.F 0 0 * s.F 1 0 * s.M 2 4 + (
      s.F 0 0 * s.F 1 1 * s.M 3 4 + (
      s.F 0 1 * s.F 1 0 * s.M 4 4 + (s.F 0 1 * s.F 1 1 * s.M 5 4 + 0))) =
      s.M 3 4 * s.F 0 0 * 1 + (s.M 3 5 * s.F 1 0 * 1 + 0) :=
      P 1 2 2 2 2 2 2 2 2 0 0 1 1 0 0
    rw [h.flip,m35] at q
    simp [swapMatrix] at q
    linear_combination q
  have m45 : s.M 4 5 = b * s.M 2 3 := by
    have q : s.F 0 0 * s.F 1 0 * s.M 2 5 + (
      s.F 0 0 * s.F 1 1 * s.M 3 5 + (
      s.F 0 1 * s.F 1 0 * s.M 4 5 + (s.F 0 1 * s.F 1 1 * s.M 5 5 + 0))) =
      s.M 3 4 * s.F 0 1 * 1 + (s.M 3 5 * s.F 1 1 * 1 + 0) :=
      P 1 2 2 2 2 2 2 2 2 0 0 1 1 1 0
    rw [h.flip,m34] at q
    simp [swapMatrix] at q
    linear_combination q
  have m52 : s.M 5 2 = s.M 2 3 := by
    have q : s.F 0 0 * s.F 0 0 * s.M 2 2 + (
      s.F 0 0 * s.F 0 1 * s.M 3 2 + (
      s.F 0 1 * s.F 0 0 * s.M 4 2 + (s.F 0 1 * s.F 0 1 * s.M 5 2 + 0))) =
      s.M 2 2 * s.F 0 0 * 1 + (s.M 2 3 * s.F 1 0 * 1 + 0) :=
      P 1 2 2 2 2 2 2 2 2 0 0 0 0 0 0
    rw [h.flip] at q
    simp [swapMatrix] at q
    linear_combination q
  have m53 : s.M 5 3 = s.M 2 2 := by
    have q : s.F 0 0 * s.F 0 0 * s.M 2 3 + (
      s.F 0 0 * s.F 0 1 * s.M 3 3 + (
      s.F 0 1 * s.F 0 0 * s.M 4 3 + (s.F 0 1 * s.F 0 1 * s.M 5 3 + 0))) =
      s.M 2 2 * s.F 0 1 * 1 + (s.M 2 3 * s.F 1 1 * 1 + 0) :=
      P 1 2 2 2 2 2 2 2 2 0 0 0 0 1 0
    rw [h.flip] at q
    simp [swapMatrix] at q
    linear_combination q
  have m54 : s.M 5 4 = -s.M 2 3 := by
    have q : s.F 0 0 * s.F 0 0 * s.M 2 4 + (
      s.F 0 0 * s.F 0 1 * s.M 3 4 + (
      s.F 0 1 * s.F 0 0 * s.M 4 4 + (s.F 0 1 * s.F 0 1 * s.M 5 4 + 0))) =
      s.M 2 4 * s.F 0 0 * 1 + (s.M 2 5 * s.F 1 0 * 1 + 0) :=
      P 1 2 2 2 2 2 2 2 2 0 0 0 1 0 0
    rw [h.flip,m25] at q
    simp [swapMatrix] at q
    linear_combination q
  have m55 : s.M 5 5 = s.M 2 2 := by
    have q : s.F 0 0 * s.F 0 0 * s.M 2 5 + (
      s.F 0 0 * s.F 0 1 * s.M 3 5 + (
      s.F 0 1 * s.F 0 0 * s.M 4 5 + (s.F 0 1 * s.F 0 1 * s.M 5 5 + 0))) =
      s.M 2 4 * s.F 0 1 * 1 + (s.M 2 5 * s.F 1 1 * 1 + 0) :=
      P 1 2 2 2 2 2 2 2 2 0 0 0 1 1 0
    rw [h.flip,m24] at q
    simp [swapMatrix] at q
    linear_combination q
  exact ⟨m24,m25,m32,m33,m34,m35,m42,m43,m44,m45,m52,m53,m54,m55⟩

/-- The linear pentagons reduce the remaining data to six entries.
The scale of the inclusion of the unit is still arbitrary. -/
theorem Small.shape :
    s = family b (s.M 0 0) (s.D 0 0) (s.M 0 2) (s.M 2 0) (s.M 2 2) (s.M 2 3) := by
  obtain ⟨e01,d11,e10,d01,e00,d10,e11⟩ := cube_unit_and_sign P h
  obtain ⟨m01,m10,m11,m12,m03,m13,m04,m14,m05,m15⟩ := first_rows P h
  obtain ⟨m21,m30,m31,m40,m41,m50,m51⟩ := first_columns P h
  obtain ⟨m24,m25,m32,m33,m34,m35,m42,m43,m44,m45,m52,m53,m54,m55⟩ := repeated P h
  refine Coordinates.ext h.yyy h.yyx h.sign h.yxx₀ h.yxx₁ h.xyy h.xyx₀
    (h.xyx₁.trans h.sign) h.xxy₀ h.xxy₁ h.flip h.diagonal h.skew ?_ ?_ ?_
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | assumption

end CatLib.EvenE6.Coordinates
