/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:53:47 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Grothendieck
public import CatLib.TensorCategory.Condensation.SchurRescale
public import CatLib.FusionCategory.Dimension.Gap

/-! # Global dimension and the two normalizations of the diagonal algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory QuantumSchur MonObj Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

attribute [local instance] cstar
variable {I : Type} [Fintype I] (R : I ≃ SimpleClass C)
local notation "A" => diagonal R

attribute [local instance] algebra
local notation "D" => fusionGlobalFPDim (C := C) ℂ

theorem isometric : η[A] ≫ dagger η[A] = 𝟙 (𝟙_ (Mat_ (Pairs C))) := by
  change dagger (counit R) ≫ dagger (dagger (counit R)) = _
  rw [DaggerCategory.dagger_dagger,unit_isometry]

theorem unit_ne : η[A] ≠ 0 := fun z =>
  id_unit (scalarUnit C) (by rw [← isometric R,z,zero_comp])

theorem total_haar : haar (scalarUnit C) A (𝟙 A) = (D : ℂ) := by
  let := Fintype.ofEquiv I R
  let B := fusionBasedRingData (C := C) ℂ
  let Q := fusionCategorification (C := C) ℂ
  let := B.integralStar
  let := BasedRingData.complexStarModule («A» := ↥(fusionMatrixAlgebra (C := C) ℂ))
  have h := (grothendieckModel Q R).integral 1
  rw [Coordinates.one] at h
  refine h.symm.trans ?_
  change (∑ i, (B.fpDim (B.basis i) : ℂ) ^ 2 * (1 : SimpleClass C → ℂ) i) = _
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C)),Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Q.fpDim_basis,Pi.one_apply,_root_.mul_one,Complex.ofReal_pow]
  rfl

/-- With isometric unit the specialness scalar is the global dimension. -/
theorem special : dagger μ[A] ≫ μ[A] = (D : ℂ) • 𝟙 A := by
  have h := convolution_id (scalarUnit C) (frobenius R)
    (connected_of_commuting (scalarUnit C) (coordinates R).commuting (unit_ne R)) (unit_ne R) (𝟙 A)
  have m : mass (scalarUnit C) A = 1 := by
    rw [mass,isometric,← scalar_id (scalarUnit C) 1,one_smul]
  rwa [total_haar,m,div_one,convolution,id_tensorHom_id,id_comp] at h

theorem dimension_pos (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    0 < fusionGlobalFPDim (C := C) ℂ :=
  zero_lt_one.trans_le (one_le_fusionGlobalFPDim ℂ C)

def qScale (C : Type*) [Category* C] [UnitaryFusionCategory C] : ℂ :=
  (↑(Real.sqrt (fusionGlobalFPDim (C := C) ℂ)) : ℂ)⁻¹

theorem qScale_ne (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    qScale C ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (dimension_pos C)).ne')

/-- With multiplication divided by the square root of the global
dimension we get a normalized Q-system, hence a separable algebra. -/
theorem normalized :
    letI := rescale A (qScale C) (qScale_ne C)
    IsNormalizedQSystem (diagonal R) := by
  have t := rescale_frobenius (qScale C) (qScale_ne C) (frobenius R)
  have h : dagger (qScale C • μ[A]) ≫ (qScale C • μ[A]) = 𝟙 A := by
    have n := Complex.ofReal_ne_zero.mpr (dimension_pos C).ne'
    rw [dagger_smul,Linear.smul_comp,Linear.comp_smul,special,smul_smul,smul_smul]
    suffices star (qScale C) * qScale C * (D : ℂ) = 1 by rw [this,one_smul]
    simp only [qScale,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,
      ← Complex.ofReal_mul,Real.mul_self_sqrt (dimension_pos C).le,inv_mul_cancel₀ n]
  let := rescale A (qScale C) (qScale_ne C)
  exact ⟨t,h⟩

end CatLib.LongoRehren
