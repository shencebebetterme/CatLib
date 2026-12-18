/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:11:20 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Stabilizer
public import CatLib.FusionCategory.Grading.FaithfulSimple

/-! # Common adjoint constituents of dimension-two simples -/

@[expose] public section
noncomputable section
namespace CatLib.DegreeTwo
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "I" => SimpleClass C
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))
local notation "e" => fusionUnitClass (C := C) k
local notation "B" => fusionBasedRingData (C := C) k
local notation "P" => ClosedSimpleClasses.invertibles k C

def Small (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [BraidedFusionCategory k C] : Prop :=
  ∀ i : SimpleClass C, fusionFPDim k i.rep = 1 ∨ fusionFPDim k i.rep = 2

variable (s : Small k C)

include s in
theorem two {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) : d i = 2 :=
  (s i).resolve_left fun h => hi (tensorInvertible_of_fusionFPDim_sq k i (by rw [h,one_pow]))

variable [Fintype (SimpleClass C)]
abbrev contains (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (i l : SimpleClass C) :=
  (fusionBasedRingData k).Occurs i (fusionDualClass k i) l

theorem nz (i j l : SimpleClass C) :
    realFusionMatrix k i l j ≠ 0 ↔ (B).Occurs i j l := by
  change (fusionMultiplicity k i.rep j.rep l.rep : ℝ) ≠ 0 ↔ _
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, PositiveBasis.Occurs, fusion_coeff_ne_zero_iff, fusionMultiplicity]
  exact Module.finrank_pos_iff_exists_ne_zero

theorem one_le_entry {i j l : SimpleClass C} (a : (B).Occurs i j l) :
    1 ≤ realFusionMatrix k i l j := by
  have h := (nz i j l).mpr a
  change (fusionMatrix k i.rep l j : ℝ) ≠ 0 at h
  rw [Nat.cast_ne_zero] at h
  change 1 ≤ (fusionMatrix k i.rep l j : ℝ)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem unit_entry (i : SimpleClass C) :
    realFusionMatrix k i (e) (fusionDualClass k i) = 1 := by
  have u := realFusionMatrix_unitColumn k (fusionDualClass k i) (fusionDualClass k i)
  rw [realFusionMatrix_dual,Matrix.transpose_apply,ite_eq_left rfl] at u
  exact u

theorem unit_contains (i : SimpleClass C) : contains k i (e) :=
  (nz _ _ _).mp (by rw [unit_entry]; norm_num)

theorem entry_unit (i : SimpleClass C) : realFusionMatrix k (e) i i = 1 := by
  have a := congrArg (fun M : Matrix I I ℤ => M i i) (simpleFusionMatrix_unit (C := C) k)
  rw [Matrix.one_apply_eq] at a
  change (fusionMatrix k (e).rep i i : ℤ) = 1 at a
  change (fusionMatrix k (e).rep i i : ℝ) = 1
  exact_mod_cast a

include s in
/-- If the only common summand of XX* and YY* were the unit, X*Y
would have squared multiplicity sum one and could not have dimension four. -/
theorem intersection {i j : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep)
    (hj : ¬ IsTensorInvertible j.rep) :
    ∃ a, a ≠ e ∧ contains k i a ∧ contains k j a := by
  have gram := congrArg (fun A : Matrix I I ℝ => A j j)
    (realFusionMatrix_mul k i (fusionDualClass k i))
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    realFusionMatrix_dual,Matrix.transpose_apply] at gram
  by_contra! h
  have eq : ∑ l, realFusionMatrix k i j l * realFusionMatrix k i j l = 1 := by
    rw [gram,Finset.sum_eq_single (e)]
    · rw [unit_entry,entry_unit,mul_one]
    · intro l _ ne
      apply mul_eq_zero.mpr
      by_cases a : contains k i l
      · right
        by_contra nz'
        exact ((B).occurs_right_dual l j j).mp ((nz l j j).mp nz') (h l ne a)
      · left
        exact not_ne_iff.mp (fun z => a ((nz _ _ _).mp z))
    · simp
  have tot := fpDim_mul_simple k (fusionDualClass k i) j
  rw [fpDim_dualClass,two s hi,two s hj] at tot
  simp only [realFusionMatrix_dual,Matrix.transpose_apply] at tot
  have le : ∑ l, realFusionMatrix k i j l * d l ≤
      2 * ∑ l, realFusionMatrix k i j l * realFusionMatrix k i j l := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    by_cases z : realFusionMatrix k i j l = 0
    · simp [z]
    have b := one_le_entry ((nz _ _ _).mp z)
    rcases s l with he|he <;> dsimp only <;> rw [he] <;> nlinarith
  rw [eq,tot] at le
  norm_num at le

end CatLib.DegreeTwo
