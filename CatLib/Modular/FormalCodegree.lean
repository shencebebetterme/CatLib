/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:07:10 +08:00
-/
module

public import CatLib.Modular.CentralCharge
public import CatLib.Modular.ProjectiveActionOver
import CatLib.Modular.SplitCriterion
import CatLib.TensorCategory.ModularUnitary.Theorems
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

/-- Unitary and algebraic generators in both Hopf-link conventions.
The sign of the square root does not affect the assertion. -/
theorem normalized_modular_unitary {z : ℂ} (hz : z ^ 2 = ∑ i : L, d i ^ 2) :
    let S := r.sMatrix ℂ
    let U := Matrix.of (fun i j : L => S (fusionDualClass ℂ i) j)
    let T := Matrix.diagonal (twistScalar ℂ r)
    (z⁻¹ • S) * (z⁻¹ • S)ᴴ = 1 ∧ (z⁻¹ • U) * (z⁻¹ • U)ᴴ = 1 ∧ T * Tᴴ = 1 ∧
      ∀ i j : L, IsAlgebraic ℚ ((z⁻¹ • S) i j) ∧ IsAlgebraic ℚ (T i j) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  have hd := hz.trans (r.intrinsicDim_eq_sum ℂ).symm
  obtain ⟨_, ⟨u,v⟩, a⟩ := TensorCategory.sMatrix_tMatrix_unitary_proved r.θ hm z hd
  have hd' := hz.trans (premodularDim_eq_sum_over ℂ r).symm
  rw [hm.1.premodularDim_eq_sum ℂ] at hd'
  have w := Matrix.mem_unitaryGroup_iff.mp (hm.inv_smul_sMatrix_mem_unitaryGroup hd')
  rw [dualSMatrix_eq_over] at u
  refine ⟨w, u, v, fun i j => ?_⟩
  have x := (a (fusionDualClass ℂ i) j).1
  rw [dualSMatrix_eq_over, Matrix.smul_apply, Matrix.of_apply, fusionDualClass_involutive] at x
  exact ⟨x, (a i j).2⟩

/-- Unitarity of the normalized Hopf link, in the form `Sᴴ S = D · 1`. -/
theorem modular_sMatrix_conjTranspose_mul :
    (r.sMatrix ℂ)ᴴ * r.sMatrix ℂ = ((D : ℝ) : ℂ) • (1 : Matrix L L ℂ) := by
  let z : ℂ := ‖ribbonGaussSum r‖
  have nz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussSum_ne_zero r hm))
  have mass : z ^ 2 = ∑ i : L, d i ^ 2 := by
    rw [← gaussSum_mul_conj r hm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hz : ((D : ℝ) : ℂ) = z ^ 2 := by
    rw [mass, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ribbonSimpleDimension_real, sq]
  have h := mul_eq_one_comm.mp (normalized_modular_unitary r hm mass).1
  have st : star z = z := Complex.conj_ofReal _
  rw [Matrix.conjTranspose_smul, star_inv₀, st, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, inv_pow] at h
  rw [hz, ← h, smul_inv_smul₀ (pow_ne_zero 2 nz)]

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
