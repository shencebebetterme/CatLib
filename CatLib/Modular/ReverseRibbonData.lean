/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:47:23 +08:00
-/
module

public import CatLib.Modular.RibbonModularRelation
public import CatLib.TensorCategory.Ribbon.ReversePivotal
public import CatLib.TensorCategory.Ribbon.Reverse
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.Modular.IntegerGaussSumOver
public import CatLib.Modular.ProjectiveCongruenceOver

/-! # Ribbon data under reversal of the braiding -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (r : RibbonStructure C)

theorem reverseRibbon_twist_over (i : SimpleClass C) :
    (let s := r.reverse; letI := reverseBraiding C; twistScalar k s i) = (twistScalar k r i)⁻¹ := by
  apply smul_left_injective k (id_nonzero i.rep)
  refine (let s := r.reverse; letI := reverseBraiding C; twistScalar_smul_id k s i).trans ?_
  exact r.reverse_smul (twistScalar_smul_id k r i).symm (Vafa.twistUnit k r i).ne_zero

theorem reverseRibbon_dimension_over (i : SimpleClass C) :
    (let s := r.reverse; letI := reverseBraiding C; ribbonSimpleDimensionOver k s i) =
      ribbonSimpleDimensionOver k r i := by
  change quantumDimension k (r.θ.inv.app i.rep ≫
    (@drinfeldIso C _ _ (reverseBraiding C) i.rep _ _).hom) =
    quantumDimension k (r.θ.hom.app i.rep ≫ (drinfeldIso i.rep).hom)
  have e := reverseRibbon_twist_over k r i
  have f : r.θ.inv.app i.rep = (twistScalar k r i)⁻¹ • 𝟙 i.rep := by
    let s := r.reverse
    let := reverseBraiding C
    rw [← e]
    exact (twistScalar_smul_id k s i).symm
  erw [reverseDrinfeldIso_hom k r.toBraidingTwist i, balancedTwistScalar_ribbon,
    balancedTwistScalar_ribbon, ribbonTwist_dual_over, f, ← twistScalar_smul_id k r i,
    Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp, mul_smul,
    inv_smul_smul₀ (Vafa.twistUnit k r i).ne_zero]

variable [Fintype (SimpleClass C)]

/-- The common twist period is invariant under reversing the braiding. -/
theorem reverseRibbon_level :
    (let s := r.reverse; letI := reverseBraiding C; ribbonTwistLevelOver k s) =
      ribbonTwistLevelOver k r := by
  have h (n : ℕ) : (let s := r.reverse; letI := reverseBraiding C; ribbonTwistLevelOver k s) ∣ n ↔
      ribbonTwistLevelOver k r ∣ n := by
    simp only [ribbonTwistLevelOver_dvd_iff, reverseRibbon_twist_over, inv_pow, inv_eq_one]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

/-- Reversal reflects the index of the Gauss sum, in any characteristic. -/
theorem reverseRibbon_integerGaussSumOver (n : ℤ) :
    (let s := r.reverse; letI := reverseBraiding C; integerGaussSumOver k s n) =
      integerGaussSumOver k r (-n) := by
  simp only [integerGaussSumOver, reverseRibbon_dimension_over, reverseRibbon_twist_over,
    inv_zpow, zpow_neg]

end

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C)

theorem reverseRibbon_twist (i : SimpleClass C) :
    (let s := r.reverse; letI := reverseBraiding C; twistScalar ℂ s i) = (twistScalar ℂ r i)⁻¹ :=
  reverseRibbon_twist_over ℂ r i

theorem reverseRibbon_dimension (i : SimpleClass C) :
    (let s := r.reverse; letI := reverseBraiding C; ribbonSimpleDimension s i) =
      ribbonSimpleDimension r i :=
  reverseRibbon_dimension_over ℂ r i

variable [Fintype (SimpleClass C)]

/-- Reversal conjugates the Hopf matrix, including for nonpositive pivots. -/
theorem reverseRibbon_sMatrix (i j : SimpleClass C) :
    (let s := r.reverse; letI := reverseBraiding C; s.sMatrix ℂ i j) = conj (r.sMatrix ℂ i j) := by
  have e := congrArg conj (sMatrix_balancing_sum r i j)
  have f := (let s := r.reverse; letI := reverseBraiding C; sMatrix_balancing_sum s i j)
  simp only [map_mul,map_sum,map_natCast,ribbonTrace_id_eq_ribbonSimpleDimension,
    ribbonSimpleDimension_real] at e
  simp only [ribbonTrace_id_eq_ribbonSimpleDimension,reverseRibbon_twist,
    reverseRibbon_dimension] at f
  simp_rw [← Complex.inv_eq_conj (ribbonTwist_norm_one r _)] at e
  exact mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (Vafa.twistUnit ℂ r i).ne_zero)
    (inv_ne_zero (Vafa.twistUnit ℂ r j).ne_zero)) (f.trans e.symm)

end CatLib.FusionCenter
