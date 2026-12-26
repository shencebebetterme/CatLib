/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:25:14 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Join

/-! # Counting simple summands in products of fusion subcategories

For simples i,j, the sum of squared multiplicities in i ⊗ j is the scalar
product of the multiplicities of i* ⊗ i and j ⊗ j*. Only the intersection
of the two subcategories contributes. This is the join estimate used in
quantum-topology R226 (revision 4934c65). We work directly with CatLib's
real fusion matrices.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "M" => realFusionMatrix (C := C) k
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))

omit [IsAlgClosed k] in
theorem realFusionMatrix_nonneg (a i j : I) : 0 ≤ M a i j :=
  Nat.cast_nonneg _

/-- The multiplicity of a simple in its translate is bounded by the FP dimension
of the translating object. -/
theorem realFusionMatrix_diag_le (a i : I) : M a i i ≤ d a := by
  apply le_of_mul_le_mul_right _ (fusionFPDim_rep_pos k i)
  rw [← fpDim_mul_simple k a i]
  exact Finset.single_le_sum (f := fun j => M a j i * d j)
    (fun j _ => mul_nonneg (realFusionMatrix_nonneg k _ _ _) (fusionFPDim_rep_pos k j).le)
    (Finset.mem_univ i)

/-- The diagonal of the Gram matrix of a fusion matrix. -/
theorem sum_sq_fusion_column (a i : I) :
    ∑ j : I, M a j i ^ 2 = ∑ l : I, M (fusionDualClass k a) l a * M l i i := by
  have e := congrArg (fun m : Matrix I I ℝ => m i i)
    (realFusionMatrix_mul k (fusionDualClass k a) a)
  rw [realFusionMatrix_dual, Matrix.mul_apply, Matrix.sum_apply] at e
  simpa only [sq, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    realFusionMatrix_dual] using e

theorem sum_sq_fusion_column_le (a i : I) : ∑ j : I, M a j i ^ 2 ≤ d a ^ 2 := by
  rw [sum_sq_fusion_column, sq]
  calc
    _ ≤ ∑ l : I, M (fusionDualClass k a) l a * d l :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (realFusionMatrix_diag_le k l i) (realFusionMatrix_nonneg k _ _ _)
    _ = _ := by rw [fpDim_mul_simple, fpDim_dualClass]

theorem sum_sq_fusion_row_le (a i : I) : ∑ j : I, M a i j ^ 2 ≤ d a ^ 2 := by
  simpa only [realFusionMatrix_dual, Matrix.transpose_apply, fpDim_dualClass] using
    sum_sq_fusion_column_le k (fusionDualClass k a) i

section Braided
variable [BraidedCategory C]

omit [IsAlgClosed k] in
theorem realFusionMatrix_comm (a i j : I) : M a j i = M i j a := by
  exact congrArg (Nat.cast : ℕ → ℝ)
    (Linear.homCongr k (Iso.refl j.rep) (β_ a.rep i.rep)).finrank_eq

theorem realFusionMatrix_dual_product (a i : I) :
    M (fusionDualClass k a) i a = M i a a := by
  rw [realFusionMatrix_dual, Matrix.transpose_apply, realFusionMatrix_comm]

end Braided

end CatLib

namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "M" => realFusionMatrix (C := C) k
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))
variable (S T : ClosedSimpleClasses k C)

theorem mem_of_diag_ne_zero {i a : I} (hi : S.mem i) (h : M a i i ≠ 0) : S.mem a := by
  apply S.mul _ _ _ (S.dual _ hi) hi
  rw [← realFusionMatrix_dual_product] at h
  exact fun e => h (by change (fusionMultiplicity k _ _ _ : ℝ) = 0; rw [e,Nat.cast_zero])

/-- The endomorphism dimension of a product of simples is at most the
FP dimension of the common fusion subcategory. -/
theorem sum_sq_fusion_column_le_inf {i j : I} (hi : S.mem i) (hj : T.mem j) :
    ∑ l : I, M i l j ^ 2 ≤ (S ⊓ T).fpDim := by
  rw [sum_sq_fusion_column, fpDim_eq_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro a _
  rw [realFusionMatrix_dual_product]
  split
  · rw [sq]
    exact mul_le_mul (realFusionMatrix_diag_le k _ _) (realFusionMatrix_diag_le k _ _)
      (realFusionMatrix_nonneg k _ _ _) (fusionFPDim_rep_pos k a).le
  next hn =>
    exact le_of_eq (not_ne_iff.mp fun h =>
      hn ⟨S.mem_of_diag_ne_zero hi (left_ne_zero_of_mul h),
          T.mem_of_diag_ne_zero hj (right_ne_zero_of_mul h)⟩)

/-- Estimate the rank of the join without assuming a trivial intersection. -/
theorem rank_sup_le :
    (Fintype.card (S ⊔ T).Label : ℝ) ≤
      Fintype.card S.Label * (Fintype.card T.Label : ℝ) * (S ⊓ T).fpDim := by
  let W (x : S.Label) (y : T.Label) (z : I) := M x.val z y.val ^ 2
  have cover (z : (S ⊔ T).Label) : 1 ≤ ∑ x : S.Label, ∑ y : T.Label, W x y z.val := by
    obtain ⟨i,j,hi,hj,hij⟩ := (S.mem_sup_iff_simple_product T _).mp z.property
    let x : S.Label := ⟨i,hi⟩
    let y : T.Label := ⟨j,hj⟩
    have h : 1 ≤ W x y z.val := by
      change 1 ≤ (fusionMultiplicity k i.rep j.rep z.val.rep : ℝ) ^ 2
      exact one_le_pow₀ (by exact_mod_cast hij)
    exact h.trans ((Finset.single_le_sum (f := fun y => W x y z.val)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y)).trans
        (Finset.single_le_sum (f := fun x => ∑ y : T.Label, W x y z.val)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x)))
  calc
    _ = ∑ _ : (S ⊔ T).Label, (1 : ℝ) := by simp
    _ ≤ ∑ z : (S ⊔ T).Label, ∑ x : S.Label, ∑ y : T.Label, W x y z.val :=
      Finset.sum_le_sum fun z _ => cover z
    _ ≤ ∑ _ : S.Label, ∑ _ : T.Label, (S ⊓ T).fpDim := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro y _
      rw [← Finset.sum_subtype (Finset.univ.filter (S ⊔ T).mem)
        (by simp : ∀ i, i ∈ Finset.univ.filter (S ⊔ T).mem ↔ (S ⊔ T).mem i) (W x y)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)).trans (S.sum_sq_fusion_column_le_inf T x.property y.property)
    _ = _ := by simp [mul_assoc]

end CatLib.ClosedSimpleClasses
