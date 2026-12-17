/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:13:45 +08:00
-/
module

public import CatLib.Modular.VerlindeOver

/-! # Handle insertion and the higher-genus character formula

Beauville, *Conformal blocks, fusion rules and the Verlinde formula*,
Propositions 5.9 and 6.3. We work in the regular representation of the
actual category's fusion ring, with no geometric sewing axiom as input.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped Classical
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
  (r : RibbonStructure C) (hm : r.IsModular k)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "u" => fusionUnitClass (C := C) k
local notation "d" => ribbonSimpleDimensionOver k r
local notation "D" => ∑ i : L, d i ^ 2

/-- Multiplication by the class of a simple, with coefficients in the ground field. -/
abbrev labelMatrix (i : L) : Matrix L L k :=
  (Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep)

/-- Sewing two dual labels on the same component inserts the handle
element `ω = ∑ i, [i] [iᘁ]` in the regular representation. -/
def handleMatrix : Matrix L L k :=
  ∑ i : L, labelMatrix k i * labelMatrix k (fusionDualClass k i)

include hm

/-- Every normalized Hopf row evaluates the handle to its formal codegree. -/
theorem hopf_handle_value (a : L) :
    ∑ i : L, (S a i / d a) * (S a (fusionDualClass k i) / d a) = D / d a ^ 2 := by
  simp_rw [← sMatrix_move_dual_over k r hm a, div_mul_div_comm, ← sq]
  rw [← Finset.sum_div, sMatrix_orthogonality_over k r hm, ite_eq_left rfl]

/-- Handle insertion is diagonal in the character basis. -/
theorem handleMatrix_diagonal :
    S * handleMatrix (C := C) k = diagonal (fun a => D / d a ^ 2) * S := by
  unfold handleMatrix
  rw [Matrix.mul_sum]
  simp_rw [labelMatrix, ← Matrix.mul_assoc, sMatrix_mul_fusionMatrix_over k r,
    Matrix.mul_assoc, sMatrix_mul_fusionMatrix_over k r]
  ext a b
  simp only [Matrix.sum_apply, diagonal_mul]
  simp only [← mul_assoc, ← Finset.sum_mul, hopf_handle_value k r hm]

/-- Inserting any ordered list of boundary labels followed by `g` handles
has eigenvalue `(∏ i, χ(i)) χ(ω)^g` on the row of each character `χ`. -/
theorem handle_label_diagonal (xs : List L) (g : ℕ) :
    S * ((xs.map (labelMatrix k)).prod * (handleMatrix k) ^ g) =
      diagonal (fun a => (xs.map (fun i => S a i / d a)).prod * (D / d a ^ 2) ^ g) * S := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    induction g with
    | zero => simp
    | succ g ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, handleMatrix_diagonal k r hm,
        ← Matrix.mul_assoc, diagonal_mul_diagonal]
      simp [pow_succ]
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_assoc (labelMatrix k i), ← Matrix.mul_assoc,
      show S * labelMatrix k i = _ from sMatrix_mul_fusionMatrix_over k r i,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [mul_assoc]

/-- Beauville's character formula in all genera, including genus zero.
The vacuum coefficient is the fusion-ring sewing number. Both sides
are multiplied by the global dimension to avoid negative exponents. -/
theorem handle_vacuum_formula (xs : List L) (g : ℕ) :
    D * ((xs.map (labelMatrix k)).prod * (handleMatrix (C := C) k) ^ g : Matrix L L k) u u =
      ∑ a : L, d a ^ 2 * (xs.map (fun i => S a i / d a)).prod * (D / d a ^ 2) ^ g := by
  let M := (xs.map (labelMatrix k)).prod * (handleMatrix k) ^ g
  calc
    _ = ∑ a : L, (S * M) a u * d a := by
      change D * M u u = _
      simp only [Matrix.mul_apply, Finset.sum_mul (s := Finset.univ) (f := fun i => S _ i * M i u)]
      rw [Finset.sum_comm]
      have factor (i a : L) : S a i * M i u * d a = M i u * (S i a * d a) := by
        rw [r.sMatrix_comm k a i]
        ring
      simp only [factor, ← Finset.mul_sum, sMatrix_dimension_sum_over k r hm]
      simp [M, mul_comm]
    _ = _ := by
      unfold M
      rw [handle_label_diagonal k r hm]
      apply Finset.sum_congr rfl
      intro a _
      rw [diagonal_mul, r.sMatrix_comm k a u, sMatrix_vacuum_over]
      ring

end CatLib.FusionCenter
