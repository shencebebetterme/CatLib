/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:34:17 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.RowOrbit
public import CatLib.Classification.RankFive.Cubic.Rows
public import CatLib.Classification.RankFive.PerfectDimensions

/-! # Trace and discriminant constraints from Perron orthogonality -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector CyclicCubic
open InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "K" => dimensionField C

variable (F : Frame (dimensionField C))

theorem sums (pu : IsPseudoUnitary C) :
    ∑ i : I, spread (column F i) = tr (F.vector D) ∧
    ∑ i : I, tr (column F i) ^ 2 = tr (F.vector D) := by
  have m : ∑ i : I, middle (column F i) = 0 := by
    simp [middle,Finset.sum_add_distrib,gram F pu,-column_zero]
  have h (x : Triple) : tr x ^ 2 = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + 2*middle x := by
    unfold tr middle
    ring
  have v : ∑ i : I, tr (column F i) ^ 2 = tr (F.vector D) := by
    simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,gram F pu,ite_true,m,mul_zero,add_zero]
    rfl
  refine ⟨?_,v⟩
  simp only [spread,Finset.sum_sub_distrib,← Finset.mul_sum,v,m,mul_zero,sub_zero]

theorem column_spread_pos (rank : Fintype.card I = 5) (pu : IsPseudoUnitary C)
    (perfect : Subsingleton (Skeleton C)ˣ) (deg : Module.finrank ℚ K = 3)
    (i : I) (hi : i ≠ fusionUnitClass ℂ) : 0 < spread (column F i) := by
  refine (spread_nonneg _).lt_of_ne fun h => ?_
  obtain ⟨a,ha⟩ := F.order.fixed (column_mem F pu i) (spread_zero _ h.symm).1
  have eq : fusionFPDim ℂ i.rep = (a : ℝ) := by
    simpa using congrFun ha 0
  apply perfect_irrational_of_degree rank perfect (by omega) i hi
  exact ⟨a,by simp [eq]⟩

theorem minimal (rank : Fintype.card I = 5) (pu : IsPseudoUnitary C)
    (perfect : Subsingleton (Skeleton C)ˣ) (deg : Module.finrank ℚ K = 3) :
    ∃ x, F.order.Minimal x := by
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,hi⟩ := exists_ne (fusionUnitClass (C := C) ℂ)
  exact F.order.exists_minimal (column_mem F pu i) (column_spread_pos F rank pu perfect deg i hi)

theorem nine_trace (rank : Fintype.card I = 5) (pu : IsPseudoUnitary C)
    (perfect : Subsingleton (Skeleton C)ˣ) (deg : Module.finrank ℚ K = 3)
    {x : Triple} (m : F.order.Minimal x) (nine : spread x = 9) :
    36 < tr (F.vector D) := by
  let b (i : I) : ℝ := if i = fusionUnitClass ℂ then 36 else 0
  have lo (i : I) (_ : i ∈ Finset.univ) :
      45 - b i ≤ 4*spread (column F i) + tr (column F i) ^ 2 := by
    by_cases h : i = fusionUnitClass ℂ
    · rw [h,column_unit]; norm_num [b,spread,tr,middle]
    simpa [b,h] using m.nine_column nine (column_mem F pu i)
      (column_spread_pos F rank pu perfect deg i h) (by simpa using perfect_gt_two rank perfect (by omega) i h)
  have s := Finset.sum_le_sum lo
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    (sums F pu).1,(sums F pu).2] at s
  simp [b,rank] at s
  linarith

variable (P : Rows C)

theorem Rows.reciprocal [Fintype (GrothendieckRing C →+* ℂ)] (rank : Fintype.card I = 5)
    (full : Fintype.card R = 5) (pu : IsPseudoUnitary C) :
    tr ((P.F.vector D)⁻¹) + ((P.r : ℝ)⁻¹ + (P.t : ℝ)⁻¹) = 1 := by
  have h := Codegree.full_unit_column (id : R → R) Function.injective_id
    (full.trans rank.symm) (fusionUnitClass ℂ)
  simp only [id_eq,Codegree.row_unit,one_div,ite_true] at h
  rw [P.sum pu,Fin.sum_univ_three,P.first,P.second] at h
  apply Complex.ofReal_injective
  simpa only [tr,Pi.inv_apply,Complex.ofReal_add,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_one,perron_codegree,P.F.ofReal globalFPDim_mem_dimensionField] using h

end CatLib.RankFive.Cubic
