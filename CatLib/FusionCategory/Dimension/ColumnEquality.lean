/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:00:12 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RegularMatrix

/-! # Equality in the dimension bound on a column of a fusion matrix -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))

theorem realFusionMatrix_bound (i j l : I) :
    realFusionMatrix k i l j * d j ≤ d i * d l := by
  have h := congrFun (realFusionMatrix_mulVec_fpDim k i) l
  change ∑ x, realFusionMatrix k i l x * d x = d i * d l at h
  rw [← h]
  apply single_le_sum _ (mem_univ j)
  intro x _
  exact mul_nonneg (Nat.cast_nonneg (fusionMultiplicity k i.rep x.rep l.rep))
    (fusionFPDim_rep_pos k x).le

/-- If all constituents of i ⊗ j are in S, and S has exactly the squared
dimension of j, then every entry of that column attains the row bound. -/
theorem column_equality (i j : I) (S : Finset I)
    (supp : ∀ l, realFusionMatrix k i l j ≠ 0 → l ∈ S)
    (size : ∑ l ∈ S, d l ^ 2 = d j ^ 2) (l : I) (hl : l ∈ S) :
    realFusionMatrix k i l j * d j = d i * d l := by
  have p : ∑ x ∈ S, realFusionMatrix k i x j * d x = d i * d j := by
    rw [← fpDim_mul_simple]
    exact sum_subset (subset_univ _) (fun x _ n => by
      rw [not_ne_iff.mp (mt (supp x) n),zero_mul])
  have b (x : I) (_ : x ∈ S) :
      realFusionMatrix k i x j * d j * d x ≤ d i * d x * d x :=
    mul_le_mul_of_nonneg_right (realFusionMatrix_bound k i j x) (fusionFPDim_rep_pos k x).le
  have e : ∑ x ∈ S, realFusionMatrix k i x j * d j * d x = ∑ x ∈ S, d i * d x * d x := by
    simp_rw [mul_right_comm (realFusionMatrix k i _ j) (d j),mul_assoc (d i),←sq]
    rw [←sum_mul,←mul_sum,p,size,pow_two,mul_assoc]
  exact mul_right_cancel₀ (fusionFPDim_rep_pos k l).ne' ((sum_eq_sum_iff_of_le b).mp e l hl)

/-- A simple of dimension less than two forces multiplicity one throughout
the column in the equality case. -/
theorem column_multiplicity_one (i j : I) (S : Finset I)
    (supp : ∀ l, realFusionMatrix k i l j ≠ 0 → l ∈ S)
    (size : ∑ l ∈ S, d l ^ 2 = d j ^ 2) (small : d i < 2) (l : I) (hl : l ∈ S) :
    fusionMultiplicity k i.rep j.rep l.rep = 1 ∧ d l = d j / d i := by
  have e := column_equality k i j S supp size l hl
  have pi := fusionFPDim_rep_pos k i
  have pj := fusionFPDim_rep_pos k j
  have pl := fusionFPDim_rep_pos k l
  have le : d l ^ 2 ≤ d j ^ 2 := size ▸ single_le_sum (f:=fun x => d x ^ 2)
    (fun x _ => sq_nonneg _) hl
  have t : d l ≤ d j := by nlinarith
  let n := fusionMultiplicity k i.rep j.rep l.rep
  change (n:ℝ)*d j = d i*d l at e
  have lo : 0 < (n:ℝ) := pos_of_mul_pos_left (e.symm ▸ mul_pos pi pl) pj.le
  have hi : (n:ℝ) < 2 := (mul_lt_mul_iff_left₀ pj).mp (e.trans_lt
    ((mul_lt_mul_of_pos_right small pl).trans_le (by linarith)))
  have one : n = 1 := by
    have : n < 2 := by exact_mod_cast hi
    have : 0 < n := by exact_mod_cast lo
    omega
  rw [one,Nat.cast_one,one_mul] at e
  exact ⟨one,(eq_div_iff pi.ne').mpr ((mul_comm ..).trans e.symm)⟩

end CatLib
