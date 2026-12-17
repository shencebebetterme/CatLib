/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:56:16 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Coalgebra
public import CatLib.HopfAlgebra.AssociatedGraded.TensorAlgebra
public import Mathlib.RingTheory.Bialgebra.Basic

/-! # The associated graded bialgebra -/

@[expose] public section
noncomputable section
namespace CatLib.SplitGrading
open TensorProduct DirectSum Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A : Type*} [Field k] [Ring A] [Bialgebra k A]
  (p : SplitGrading k A) [p.IsFilteredAlgebra] [p.IsFilteredCoalgebra]

omit [p.IsFilteredCoalgebra] in
theorem augmentation_product (x y : A) :
    p.augmentation (p.product (x ⊗ₜ[k] y)) = p.augmentation x * p.augmentation y := by
  induction x using Decomposition.inductionOn p.part with
  | zero => simp
  | add _ _ ha hb => simp only [add_tmul, map_add, add_mul, ha, hb]
  | homogeneous x =>
    rename_i i
    induction y using Decomposition.inductionOn p.part with
    | zero => simp
    | add _ _ ha hb => simp only [tmul_add, map_add, mul_add, ha, hb]
    | homogeneous y =>
      rename_i j
      have h : p.product (x.val ⊗ₜ[k] y.val) ∈ p.part (i+j) :=
        gr_homogeneous _ _ (LinearMap.mul' k A) _ _ (p.tmul_mem_tensorPart p x.property y.property)
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = 0
        · subst j
          have hm := p.mul_mem_stage (p.le_stage le_rfl x.property) (p.le_stage le_rfl y.property)
          rw [zero_add, stage_zero] at hm
          rw [p.augmentation_of_zero h, p.augmentation_of_zero x.property,
            p.augmentation_of_zero y.property, product,
            gr_of_mem _ _ _ (p.tmul_mem_tensorPart p x.property y.property),
            LinearMap.mul'_apply, p.proj_same hm, Bialgebra.counit_mul]
        · rw [p.augmentation_of_pos (by omega) h, p.augmentation_of_pos hj y.property, mul_zero]
      · rw [p.augmentation_of_pos (by omega) h, p.augmentation_of_pos hi x.property, zero_mul]

theorem coproduct_product (x y : A) :
    p.coproduct (p.product (x ⊗ₜ[k] y)) = p.tensorProductMul (p.coproduct x) (p.coproduct y) := by
  induction x using Decomposition.inductionOn p.part with
  | zero => simp
  | add _ _ ha hb => simp only [add_tmul, map_add, LinearMap.add_apply, ha, hb]
  | homogeneous x =>
    induction y using Decomposition.inductionOn p.part with
    | zero => simp
    | add _ _ ha hb => simp only [tmul_add, map_add, ha, hb]
    | homogeneous y =>
      have hx := p.le_stage le_rfl x.property
      have hy := p.le_stage le_rfl y.property
      rw [product, gr_of_mem _ _ _ (p.tmul_mem_tensorPart p x.property y.property),
        LinearMap.mul'_apply, coproduct, p.gr_proj _ p.comul_filtered (p.mul_mem_stage hx hy),
        Bialgebra.comul_mul, gr_of_mem _ _ _ x.property, gr_of_mem _ _ _ y.property,
        p.tensorProductMul_proj (p.comul_filtered _ _ hx) (p.comul_filtered _ _ hy)]

instance gradedBialgebra : Bialgebra k p.Graded :=
  Bialgebra.mk' k p.Graded
    ((p.augmentation_of_zero p.one_mem).trans (Bialgebra.counit_one (R := k) (A := A)))
    (fun {x y} => p.augmentation_product x y)
    ((p.coproduct_of_zero p.one_mem).trans (Bialgebra.comul_one (R := k) (A := A)))
    (fun {x y} => p.coproduct_product x y)

end CatLib.SplitGrading
