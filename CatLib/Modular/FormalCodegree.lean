/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:07:10 +08:00
-/
module

public import CatLib.Modular.CentralCharge
public import CatLib.Modular.RibbonMatrixUnitary
public import CatLib.FusionCategory.Dimension.CodegreeDNumber

/-! # Formal codegrees of modular categories

The norm of a row of `S` is independent of the row. Dividing by the
squared dimension gives a sum of products of character values.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
open scoped ComplexConjugate Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ j : L, ‖d j‖ ^ 2

include hm

/-- Unitarity of the normalized Hopf link, in the form `Sᴴ S = D · 1`. -/
theorem modular_sMatrix_conjTranspose_mul :
    (r.sMatrix ℂ)ᴴ * r.sMatrix ℂ = ((D : ℝ) : ℂ) • (1 : Matrix L L ℂ) := by
  have mass : D = ‖ribbonGaussSum r‖ ^ 2 := by
    rw [gaussSum_norm r hm, Real.sq_sqrt (by positivity)]
  rw [mass]
  exact ribbonMatrix_unitary_of_gauss_mass r (gaussSum_ne_zero r hm) mass

/-- The formal codegree of `χᵢ` is `D / |dᵢ|²`, with no positivity
assumption on the choice of ribbon structure. -/
theorem modular_codegree (i : L) :
    ((D / ‖d i‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : L, let z := hopfLinkCharacter r i (GrothendieckRing.of j.rep)
               conj z * z := by
  have h := congrArg (fun M : Matrix L L ℂ => M i i) (modular_sMatrix_conjTranspose_mul r hm)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.smul_apply,
    Matrix.one_apply_eq,smul_eq_mul,mul_one] at h
  rw [Complex.ofReal_div,← h,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hopfLinkCharacter_simple, ribbonTrace_id_eq_ribbonSimpleDimension, sMatrix_swap r j i,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  change _ = conj (r.sMatrix ℂ i j / d i) * (r.sMatrix ℂ i j / d i)
  rw [map_div₀,div_mul_div_comm]

/-- The modular dimension ratio is an algebraic integer. -/
theorem modular_codegree_isIntegral (i : L) : IsIntegral ℤ ((D / ‖d i‖ ^ 2 : ℝ) : ℂ) := by
  rw [modular_codegree r hm]
  apply IsIntegral.sum
  intro j _
  have h := grothendieck_character_isIntegral (hopfLinkCharacter r i) (GrothendieckRing.of j.rep)
  exact (h.map (starRingEnd ℂ).toIntAlgHom).mul h

end CatLib.FusionCenter
