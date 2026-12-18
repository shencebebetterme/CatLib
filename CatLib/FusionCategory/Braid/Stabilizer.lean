/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:05:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiDimension
public import CatLib.FusionCategory.Dimension.RegularMatrix

/-! # A common divisor forces a nontrivial invertible in degree one -/

@[expose] public section
noncomputable section
namespace CatLib.CommonDivisor
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
local notation "U" => fusionUniversalGradingGroup k C
local notation "γ" => fusionUniversalGrading k C
local notation "P" => ClosedSimpleClasses.invertibles k C
local notation "B" => fusionBasedRingData (C := C) k

variable [FusionCategory k C] [Fintype (SimpleClass C)]

/-- A nontrivial common divisor of the dimensions of noninvertible simples
forces a nontrivial invertible summand in each of their adjoint products. -/
theorem exists_neutral (d : SimpleClass C → ℕ) (hd : ∀ i, fusionFPDim k i.rep = d i)
    {q : ℕ} (hq : 1 < q) (div : ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep → q ∣ d i)
    {i : SimpleClass C} (hi : ¬ IsTensorInvertible i.rep) :
    ∃ j : SimpleClass C, IsTensorInvertible j.rep ∧ (γ).degree j = 1 ∧ j ≠ fusionUnitClass k ∧
      (B).Occurs (fusionDualClass k i) i j := by
  let e : SimpleClass C := fusionUnitClass k
  let a := fusionDualClass k i
  let m (j : SimpleClass C) := fusionMatrix k a.rep j i
  have unit : m e = 1 := by
    have u : realFusionMatrix k a e i = 1 := by
      rw [show a = fusionDualClass k i from rfl,realFusionMatrix_dual,Matrix.transpose_apply,
        realFusionMatrix_unitColumn,ite_eq_left rfl]
    change (m e : ℝ) = 1 at u
    exact_mod_cast u
  have occ (j : SimpleClass C) (hj : m j ≠ 0) : (B).Occurs a i j :=
    (fusion_coeff_ne_zero_iff k a i j).mpr
      (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hj))
  have eq : ∑ j, m j * d j = d a * d i := by
    have s := fpDim_mul_simple k a i
    change ∑ j, (m j : ℝ) * fusionFPDim k j.rep = fusionFPDim k a.rep * fusionFPDim k i.rep at s
    simp only [hd] at s
    exact_mod_cast s
  have de : d e = 1 := by
    have t := fusionFPDim_rep_of_invertible k e (P).unit
    rw [hd] at t
    exact_mod_cast t
  by_contra! H
  have dv : q ∣ ∑ j ∈ Finset.univ.erase e, m j * d j := by
    apply Finset.dvd_sum
    intro j hj
    by_cases z : m j = 0
    · simp [z]
    apply dvd_mul_of_dvd_right
    apply div
    intro inv
    have u : (γ).degree e = 1 := (γ).neutralClasses.unit
    have same : (γ).degree j = 1 := ((γ).mul_degree _ _ _ (occ j z)).trans
      (((γ).mul_degree _ _ _ (occ e (by simp [unit]))).symm.trans u)
    exact occ j z (H j inv same (Finset.mem_erase.mp hj).1)
  have tot : q ∣ ∑ j, m j * d j := eq.symm ▸ dvd_mul_of_dvd_right (div i hi) _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e),unit,de,one_mul] at tot
  exact hq.not_ge (Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right dv).mp tot))

end CatLib.CommonDivisor
