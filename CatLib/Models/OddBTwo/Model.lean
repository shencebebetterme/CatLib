/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:12:31 +08:00
-/
module

public import CatLib.Models.OddBTwo.Dimensions
public import CatLib.FusionCategory.SmallGlobal.CubicOrbit
public import CatLib.FusionCategory.Pointed.Rank

/-! # Braided identification with the root-lattice sector of type B₂ at wall nine -/

@[expose] public section
noncomputable section
namespace CatLib.OddBTwo
open SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {z : ℂ}
open SmallGlobal
open scoped Classical
variable {C D : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    [Category.{0} D] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {r' : RibbonStructure D}

/-- Alcove presentation. Neither the fusion coefficients, the link matrix,
nor nondegeneracy are part of the input. -/
structure Model (r : RibbonStructure C) (z : ℂ) where
  primitive : IsPrimitiveRoot z 18
  weights : Weight ≃ SimpleClass C
  weyl : ∀ v, ribbonSimpleDimension r (weights v) = dimension z v
  casimir : ∀ v, twistScalar ℂ r (weights v) = z ^ OddBTwo.casimir v

namespace Model
variable (M : Model r z) [Fintype (SimpleClass C)]
include M

theorem size : Fintype.card (SimpleClass C) = 6 :=
  (Fintype.card_congr (labels.trans M.weights).symm).trans (Fintype.card_fin 6)

theorem global_dim : (∑ i, ribbonSimpleDimension r i ^ 2) = 9 := by
  rw [← Equiv.sum_comp M.weights]
  simp_rw [M.weyl]
  exact global M.primitive

theorem nonpointed : ¬ IsPointedTensorCategory (C:=C) := by
  intro pt
  have h := (pointed_iff_globalFPDim_eq_rank ℂ).mp pt
  rw [M.size] at h
  have w : IsWeaklyIntegralFusion (C:=C) ℂ := ⟨6,by simpa using h⟩
  have eq := (weak_eq r.toBraidingTwist.toPivotal r.isSpherical w).trans M.global_dim
  rw [h] at eq
  norm_num at eq

theorem modular : r.IsModular ℂ :=
  (table_of_nine M.global_dim M.nonpointed).some.modular

end Model

def modelOfTable [Fintype (SimpleClass C)] (T : Table r) (h : IsPrimitiveRoot z 18)
    (e : twistScalar ℂ r (T.B 0) = (z^4)⁻¹) : Model r z where
  primitive := h
  weights := labels.symm.trans T.vertex
  weyl v := by
    obtain ⟨i,rfl⟩ := labels.surjective v
    rw [Equiv.trans_apply,Equiv.symm_apply_apply,dimension_table h]
    have nz := h.ne_zero (by decide)
    have q0 : T.q 0 = -(z+z⁻¹) := by
      rw [T.q_zero,e,inv_pow,inv_inv,← pow_mul,show 4*2=8 by decide]
      field_simp
      linear_combination (z^7+1) * (Green.root h).1
    have q1 : T.q 1 = z^2+(z^2)⁻¹ := by
      have step : T.q 1 = T.q 0 ^ 2 - 2 := T.step 0
      rw [step,q0]
      field_simp
      ring
    fin_cases i
    · exact T.da 0
    · exact T.da 1
    · exact T.da 2
    · exact (T.db 0).trans q0
    · exact (T.db 1).trans q1
    exact (T.db 2).trans (T.dimension_two.trans
      (show _ = z^4+(z^4)⁻¹ by rw [e,inv_inv,add_comm]))
  casimir v := by
    obtain ⟨i,rfl⟩ := labels.surjective v
    rw [Equiv.trans_apply,Equiv.symm_apply_apply,twist_table h,T.twist,e]
    obtain ⟨e3,e6,e7,e4,_⟩ := Green.powers h _ rfl
    fin_cases i
    · exact pow_zero _
    · exact e3
    · exact e6
    · exact pow_one _
    · exact e7
    exact e4

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
open Polynomial

theorem realize (h : (∑ i, ribbonSimpleDimension r i ^ 2) = 9)
    (np : ¬ IsPointedTensorCategory (C:=C)) (hz : IsPrimitiveRoot z 18) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := conjugate C σ.toRingEquiv; Nonempty (Model r z) := by
  obtain ⟨T⟩ := table_of_nine h np
  let y := twistScalar ℂ r (T.B 0)
  obtain ⟨σ,e⟩ := exists_complex_lift_of_minpoly_root (T.primitive.isIntegral (by decide))
    (show aeval ((z^4)⁻¹) (minpoly ℤ y) = 0 by
      rw [← cyclotomic_eq_minpoly T.primitive (by decide),
        cyclotomic_eq_minpoly (Green.root hz).2.2 (by decide)]
      exact minpoly.aeval ..)
  obtain ⟨U,hu⟩ := T.conjugate_exists σ.toRingEquiv
  refine ⟨σ,?_⟩
  let := conjugate C σ.toRingEquiv
  exact ⟨modelOfTable U hz (hu.trans e)⟩

/-- Yu, Theorem 4.8. Comparison with every realization of the type B₂
adjoint alcove at a primitive eighteenth root. -/
theorem classification (h : (∑ i, ribbonSimpleDimension r i ^ 2) = 9)
    (M : Model r' z) : IsPointedTensorCategory (C:=C) ∨
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := conjugate D σ.toRingEquiv; Nonempty (LinearBraidedEquivalence ℂ C D) := by
  by_cases pt : IsPointedTensorCategory (C:=C)
  · exact Or.inl pt
  exact Or.inr (single_orbit h M.global_dim pt M.nonpointed)

end CatLib.OddBTwo
