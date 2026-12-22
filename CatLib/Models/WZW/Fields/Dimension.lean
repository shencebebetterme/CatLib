/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:52:13 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Characters
public import CatLib.Models.SlTwo.Fields.Square

/-! # Real cyclotomic bounds for the two WZW dimension fields -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open SlTwo (realField)
open Real
variable {t : DynkinType} {k : ℕ}

namespace Weight
local notation "m" => t.lacing * t.shiftedLevel k

private theorem height (t : DynkinType) (k : ℕ) : 2 ≤ t.lacing * t.shiftedLevel k :=
  (show 2 ≤ t.shiftedLevel k from t.one_lt_dualCoxeter.trans_le (Nat.le_add_left _ k)).trans
    (Nat.le_mul_of_pos_left _ t.lacing_pos)

private theorem root_ratio (a : Weight t k) (i : t.PositiveRoot) :
    ∃ b : SlTwo.Weight ((m)-2),
    sin (π * a.rootValue i / t.shiftedLevel k) / sin (π / (↑(m) : ℝ)) =
      SlTwo.qdim ((m)-2) b := by
  obtain ⟨lo,hi⟩ := a.rootExponent_mem i
  let n := (a.rootExponent i).toNat
  have cast : (n : ℝ) = t.lacing * a.rootValue i := by
    rw [← a.cast_rootExponent]
    exact_mod_cast Int.toNat_of_nonneg lo.le
  have e : π * a.rootValue i / t.shiftedLevel k = n * π / (↑(m) : ℝ) := by
    rw [cast,Nat.cast_mul]
    have nz : (t.lacing : ℝ) ≠ 0 := by exact_mod_cast t.lacing_pos.ne'
    field_simp
  have bound : n < (m) := by
    apply Int.ofNat_lt.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg lo.le]
    exact hi
  rw [e,SlTwo.sine_ratio_label (show 0 < n by unfold n; omega) bound]
  exact ⟨_,rfl⟩

theorem qdim_cyclotomic (a : Weight t k) :
    (a.qdim : ℂ) ∈ realField (2*(m)) ∧ (a.qdim : ℂ)^2 ∈ realField (m) := by
  have p := height t k
  have nz : sin (π / (↑(m) : ℝ)) ≠ 0 := by
    have e : (↑(m) : ℝ) = ((↑((m)-2) : ℝ)+2) := by rw [Nat.cast_sub p]; push_cast; ring
    rw [e]
    exact (SlTwo.Field.sin_pos _).ne'
  have mem (b : SlTwo.Weight ((m)-2)) :
      (SlTwo.qdim ((m)-2) b : ℂ) ∈ realField (2*(m)) ∧
      (SlTwo.qdim ((m)-2) b : ℂ)^2 ∈ realField (m) := by
    have e := SlTwo.Field.matrix_mem b 0
    have f := SlTwo.qdim_sq_mem b
    rw [SlTwo.sMatrix_zero_right] at e
    simp only [Nat.sub_add_cancel p] at e f
    exact ⟨e,f⟩
  let o := vacuum t k
  have ratio (i : t.PositiveRoot) :
      let z := ((sin (π * a.rootValue i / t.shiftedLevel k) /
        sin (π * o.rootValue i / t.shiftedLevel k) : ℝ) : ℂ)
      z ∈ realField (2*(m)) ∧ z^2 ∈ realField (m) := by
    obtain ⟨b,h⟩ := a.root_ratio i
    obtain ⟨c,g⟩ := o.root_ratio i
    dsimp only
    rw [← div_div_div_cancel_right₀ nz,h,g,Complex.ofReal_div,div_pow]
    exact ⟨IntermediateField.div_mem _ (mem b).1 (mem c).1,
      IntermediateField.div_mem _ (mem b).2 (mem c).2⟩
  rw [qdim,weylSineProduct,Complex.ofReal_prod,← Finset.prod_pow]
  exact ⟨IntermediateField.prod_mem _ (fun i _ => (ratio i).1),
    IntermediateField.prod_mem _ (fun i _ => (ratio i).2)⟩

end Weight

variable [Fintype (SimpleClass (W t k))]
local notation "B" => fusionBasedRingData (C := W t k) ℂ

theorem basis_fpDim (a : Weight t k) :
    (B).fpDim ((B).basis ((quantumModel t k).labels a)) = a.qdim := by
  have e := quantumModel_fpDim a
  rw [fusionFPDim_eq_basedRing,fusionObjectClass_rep] at e
  exact e

theorem global_le_iff (K : IntermediateField ℚ ℂ) :
    (B).globalFPField ≤ K ↔ ∀ a : Weight t k, (a.qdim : ℂ)^2 ∈ K := by
  constructor
  · intro h a
    rw [← basis_fpDim a]
    exact h ((B).fpDim_sq_mem_globalFPField (fusionBasedRingData_isFusion ℂ).2 _)
  · intro h
    apply adjoin_simple_le_iff.mpr
    rw [PositiveBasis.globalFPDim,Complex.ofReal_sum]
    apply K.sum_mem
    intro i _
    obtain ⟨a,rfl⟩ := (quantumModel t k).labels.surjective i
    rw [basis_fpDim,Complex.ofReal_pow]
    exact h a

theorem simple_le_iff (K : IntermediateField ℚ ℂ) :
    (B).simpleFPField ≤ K ↔ ∀ a : Weight t k, (a.qdim : ℂ) ∈ K := by
  constructor
  · intro h a
    rw [← basis_fpDim a]
    exact h ((B).mem_simpleFPField _)
  · intro h
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨a,rfl⟩ := (quantumModel t k).labels.surjective i
    have e := h a
    rw [← basis_fpDim a] at e
    exact e

theorem field_bounds :
    (B).globalFPField ≤ realField (t.lacing*t.shiftedLevel k) ∧
    (B).simpleFPField ≤ realField (2*(t.lacing*t.shiftedLevel k)) ∧
    (B).simpleFPField ≤ eigenvalueField t k := by
  refine ⟨(global_le_iff _).mpr fun a => a.qdim_cyclotomic.2,
    (simple_le_iff _).mpr fun a => a.qdim_cyclotomic.1,(simple_le_iff _).mpr fun a => ?_⟩
  rw [← t.character_qdim k a]
  exact (eigenvalueField_le_iff _).mp le_rfl _ _

end CatLib.WZW
