/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:30:58 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Commuting

/-! # Fusion subcategory containment from the product of regular elements -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)

/-- Burciu, Proposition 5.2(1), in both directions. The vacuum entry alone
detects the required inclusion through the dimension of the intersection. -/
theorem regularProduct_eq_iff :
    S.regularMatrix k * T.regularMatrix k = S.fpDim • T.regularMatrix k ↔ S ≤ T := by
  constructor
  · intro h
    have d := S.regularProduct_diagonal T
    rw [h,Matrix.smul_apply,T.regularMatrix_unitColumn,ite_eq_left T.unit] at d
    change S.fpDim • fusionFPDim k (fusionUnitClass (C := C) k).rep = _ at d
    rw [fusionFPDim_iso k (fusionUnitClassRepIso k),fusionFPDim_unit,smul_eq_mul,mul_one] at d
    by_contra n
    exact (strictMono_fpDim (show S ⊓ T < S from
      lt_of_le_not_ge inf_le_left (fun e => n (e.trans inf_le_right)))).ne d.symm
  intro h
  conv_lhs => lhs; unfold regularMatrix
  rw [Finset.sum_mul,S.fpDim_eq_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.smul_mul,T.realFusionMatrix_mul_regularMatrix i (h (Finset.mem_filter.mp hi).2),
    smul_smul,sq]

end CatLib.ClosedSimpleClasses
