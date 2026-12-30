/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:22:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.ExteriorProduct
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.TensorCategory.Deligne.FPDimension
public import CatLib.TensorCategory.Equivalence.GlobalDimension

/-! # Detecting pseudo-unitarity by multiplicativity of dimensions

If both the intrinsic dimension and the Frobenius–Perron dimension
multiply up to the same nonzero factor, pseudo-unitarity is equivalent
to pseudo-unitarity of both inputs. This covers ordinary Deligne products
and products relative to super vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem real_globalDim (C : Type*) [Category* C] [FusionCategory ℂ C] :
    ∃ d : ℝ, 0 < d ∧ d ≤ fusionGlobalFPDim (C := C) ℂ ∧ globalDim ℂ C = d := by
  let := SimpleClass.fintype ℂ C
  let s := simpleDoubleDualIso (C := C) ℂ
  obtain ⟨e,p,b⟩ := IntrinsicSphericalization.conjugate_intrinsicDimension_bounds s 1
  exact ⟨_,p,b,(FusionCategory.intrinsicDim_eq ℂ C s).trans e.symm⟩

/-- A common dimension factor cancels without a choice of pivotal structures. -/
theorem pseudoUnitary_iff_scaled_product
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E]
    {r : ℝ} (hr : r ≠ 0)
    (dim : globalDim ℂ C * globalDim ℂ D = globalDim ℂ E * (r : ℂ))
    (fp : fusionGlobalFPDim (C := C) ℂ * fusionGlobalFPDim (C := D) ℂ =
      fusionGlobalFPDim (C := E) ℂ * r) :
    IsPseudoUnitary E ↔ IsPseudoUnitary C ∧ IsPseudoUnitary D := by
  rw [isPseudoUnitary_iff_globalDim, isPseudoUnitary_iff_globalDim, isPseudoUnitary_iff_globalDim]
  constructor
  · intro h
    obtain ⟨c,hc,bc,ec⟩ := real_globalDim C
    obtain ⟨d,hd,bd,ed⟩ := real_globalDim D
    rw [ec,ed,h,← Complex.ofReal_mul,← Complex.ofReal_mul,← fp,Complex.ofReal_inj] at dim
    have eh : c = fusionGlobalFPDim (C := C) ℂ := by
      refine bc.antisymm (le_of_not_gt fun lt => ?_)
      exact ((mul_lt_mul_of_pos_right lt hd).trans_le
        (mul_le_mul_of_nonneg_left bd (hc.le.trans bc))).ne dim
    rw [ec,ed,eh]
    rw [eh] at dim
    exact ⟨rfl,congrArg Complex.ofReal (mul_left_cancel₀ (hc.trans_le bc).ne' dim)⟩
  · rintro ⟨c,d⟩
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hr)
    rw [← dim,c,d,← Complex.ofReal_mul,fp,Complex.ofReal_mul]

universe v

/-- The ordinary Deligne product detects pseudo-unitarity of both factors. -/
theorem TensorCategory.IsDeligneProduct.pseudoUnitary_iff
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E]
    {T : C × D ⥤ E} [T.Monoidal] (h : IsDeligneProduct ℂ T) :
    IsPseudoUnitary E ↔ IsPseudoUnitary C ∧ IsPseudoUnitary D := by
  let := AdmitsFusion.ofExisting ℂ C
  let := AdmitsFusion.ofExisting ℂ D
  let := AdmitsFusion.ofExisting ℂ E
  apply pseudoUnitary_iff_scaled_product (r := 1) one_ne_zero
  · rw [h.globalDim_eq_mul, Complex.ofReal_one, mul_one]
  · rw [h.FPdimCat_eq_mul, mul_one]

end CatLib
