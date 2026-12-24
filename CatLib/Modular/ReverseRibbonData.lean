/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:47:23 +08:00
-/
module

public import CatLib.Modular.RibbonModularRelation
public import CatLib.TensorCategory.Ribbon.ReversePivotal
public import CatLib.TensorCategory.Module.ActionEnd.ReverseFourier

/-! # Ribbon data under reversal of the braiding -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C)

theorem reverseRibbon_twist (i : SimpleClass C) :
    (let s := r.reverse; letI := reverseBraiding C; twistScalar ℂ s i) = (twistScalar ℂ r i)⁻¹ := by
  apply smul_left_injective ℂ (id_nonzero i.rep)
  refine (let s := r.reverse; letI := reverseBraiding C; twistScalar_smul_id ℂ s i).trans ?_
  change r.θ.inv.app i.rep = _
  apply (cancel_epi (r.θ.hom.app i.rep)).mp
  erw [Iso.hom_inv_id_app, ← twistScalar_smul_id ℂ r i, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, smul_inv_smul₀ (Vafa.twistUnit ℂ r i).ne_zero]
  rfl

theorem reverseRibbon_dimension (i : SimpleClass C) :
    (let s := r.reverse; letI := reverseBraiding C; ribbonSimpleDimension s i) =
      ribbonSimpleDimension r i := by
  change quantumDimension ℂ (r.θ.inv.app i.rep ≫
    (@drinfeldIso C _ _ (reverseBraiding C) i.rep _ _).hom) =
    quantumDimension ℂ (r.θ.hom.app i.rep ≫ (drinfeldIso i.rep).hom)
  have e := reverseRibbon_twist r i
  have f : r.θ.inv.app i.rep = (twistScalar ℂ r i)⁻¹ • 𝟙 i.rep := by
    let s := r.reverse
    let := reverseBraiding C
    rw [← e]
    exact (twistScalar_smul_id ℂ s i).symm
  erw [reverseDrinfeldIso_hom ℂ r.toBraidingTwist i, balancedTwistScalar_ribbon,
    balancedTwistScalar_ribbon, ribbonTwist_dual, f, ← twistScalar_smul_id ℂ r i,
    Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp, mul_smul,
    inv_smul_smul₀ (Vafa.twistUnit ℂ r i).ne_zero]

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
