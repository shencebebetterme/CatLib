/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:18:29 +08:00
-/
module

public import CatLib.Modular.HandleFormula
public import Mathlib.Data.Matrix.Basis

/-! # Fusion matrices and Hopf-link eigenvalues generate every matrix
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)
local notation "I" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "u" => fusionUnitClass (C := C) k
local notation "d" => ribbonSimpleDimensionOver k r
local notation "D" => ∑ a : I, d a ^ 2
local notation "N" => labelMatrix (C := C) k

/-- The diagonal eigenvalues of fusion by one simple. -/
abbrev hopfDiagonal (i : I) : Matrix I I k := diagonal fun a : I => S a i / d a

local notation "H" => hopfDiagonal k r

/-- The two families of the Verlinde diagonalization. A left fusion
matrix has inputs in columns. -/
def fusionOperators : Set (Matrix I I k) :=
  Set.range (N) ∪ Set.range (H)

omit [BraidedCategory C] in
/-- A single vacuum projector and two fusions give any matrix unit. -/
theorem fusion_vacuum_fusion (i j : I) :
    N i * single u u (1 : k) * N (fusionDualClass k j) = single i j 1 := by
  have col (a b : I) : (N a) b u = if b = a then 1 else 0 := by
    have h := congrArg (fun z : ℤ => (z : k)) (simpleFusionMatrix_unitColumn k a b)
    simpa [labelMatrix,simpleFusionMatrix,Int.cast_natCast,apply_ite Int.cast,Int.cast_one,
      Int.cast_zero] using h
  have row (a b : I) : (N (fusionDualClass k a)) u b = if b = a then 1 else 0 := by
    have h := congrArg (fun z : ℤ => (z : k)) (fusionMultiplicity_unit k (fusionDualClass k a) b)
    simp only [Int.cast_natCast,apply_ite Int.cast,Int.cast_one,Int.cast_zero,
      (fusionDualClass_involutive (C := C) k).injective.eq_iff,eq_comm (a := a)] at h
    exact h
  ext a b
  simp [labelMatrix,Matrix.mul_apply,Matrix.single,ite_and,eq_comm]
  rw [show (fusionMatrix k i.rep a u : k) = _ from col i a,
    show (fusionMatrix k (fusionDualClass k j).rep u b : k) = _ from row j b]
  by_cases hi : i = a <;> simp [hi,Ne.symm,eq_comm]

/-- The reverse intertwining exchanges a label with its dual. -/
theorem sMatrix_mul_hopfDiagonal_over (i : I) :
    S * H i = N (fusionDualClass k i) * S := by
  have hn : N (fusionDualClass k i) = (N i).transpose := by
    ext a b
    have he := congrArg (fun M : Matrix I I ℤ => (M a b : k)) (simpleFusionMatrix_dual k i)
    simpa [labelMatrix,simpleFusionMatrix] using he
  have hs : (S).transpose = S := Matrix.ext fun a b => r.sMatrix_comm k b a
  have he := congrArg Matrix.transpose (sMatrix_mul_fusionMatrix_over k r i)
  rw [Matrix.transpose_mul,Matrix.transpose_mul,hs,Matrix.diagonal_transpose] at he
  rw [hn]
  exact he.symm

include hm

/-- The dimension weighted sum of Hopf-link diagonals isolates the vacuum. -/
theorem hopf_diagonal_sum :
    ∑ i : I, d i • (H i) = (D / d u) • single u u (1 : k) := by
  ext a b
  by_cases h : a = b
  · subst b
    simp only [hopfDiagonal,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,diagonal_apply_eq,
      Matrix.single,of_apply,and_self,mul_ite,mul_one,mul_zero]
    simp_rw [← mul_div_assoc,mul_comm (d _)]
    rw [← Finset.sum_div,sMatrix_dimension_sum_over k r hm]
    split <;> simp_all [eq_comm]
  · simp [hopfDiagonal,Matrix.sum_apply,Matrix.smul_apply,h,Matrix.single]
    aesop

/-- For any modular ribbon category these two families generate the
whole matrix algebra over the ground field. -/
theorem adjoin_fusionOperators : Algebra.adjoin k (fusionOperators k r) = ⊤ := by
  let B := Algebra.adjoin k (fusionOperators k r)
  have hf (i : I) : N i ∈ B := Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩)
  have hh (i : I) : H i ∈ B := Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)
  have hv : single u u (1 : k) ∈ B := by
    have h : ∑ i : I, d i • (H i) ∈ B := B.sum_mem fun i _ => B.smul_mem (hh i) _
    rw [hopf_diagonal_sum k r hm] at h
    have nz : D / d u ≠ 0 := div_ne_zero (ribbonGlobalDimension_ne_zero_over k r hm)
      (ribbonSimpleDimensionOver_ne_zero k r u)
    have hx := B.smul_mem h (D / d u)⁻¹
    rwa [inv_smul_smul₀ nz] at hx
  refine top_unique fun M hM => ?_
  clear hM
  change M ∈ B
  induction M using Matrix.induction_on' with
  | h_zero => exact B.zero_mem
  | h_add _ _ ha hb => exact B.add_mem ha hb
  | h_std_basis i j x =>
    have h := B.mul_mem (B.mul_mem (hf i) hv) (hf (fusionDualClass k j))
    rw [fusion_vacuum_fusion] at h
    simpa [Matrix.smul_single] using B.smul_mem h x

end CatLib.FusionCenter
