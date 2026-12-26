/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.Data.TwistOrder
public import CatLib.Modular.Vafa.Properties
public import CatLib.TensorCategory.ModularRelations

@[expose] public section
open CatLib
/-! # Unitarity of the S-matrix and the T-matrix of a modular category -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section Vafa

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- Vafa's theorem for a modular category over an algebraically closed field of characteristic
zero: the twist of every simple object is a root of unity. -/
theorem IsModular.exists_twistScalar_pow_eq_one {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (a : SimpleClass C) : ∃ n : ℕ, 0 < n ∧ twistScalar k θ a.rep ^ n = 1 := by
  have := h.1.1
  have hr : IsRibbon θ := h.1.2
  have hb := fun z : SimpleClass C => AdmitsLocallyFinite.bijective_algebraMap_end k z.rep
  let T : SimpleClass C → kˣ := fun x => Units.mk0 _ (twistScalar_out_ne_zero k θ x)
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq
    (∑ x : SimpleClass C, ribbonScalarDim k θ x.rep ^ 2) (n := 2) (by norm_num)
  have hamv : ∀ i j m r : SimpleClass C,
      (T i * T j * T m * T r) ^ (∑ p : SimpleClass C,
          fusionMultiplicity k i.rep j.rep p.rep * fusionMultiplicity k p.rep m.rep r.rep)
        = ∏ p : SimpleClass C, T p ^ (fusionMultiplicity k i.rep j.rep p.rep
              * fusionMultiplicity k p.rep m.rep r.rep
            + fusionMultiplicity k i.rep m.rep p.rep * fusionMultiplicity k j.rep p.rep r.rep
            + fusionMultiplicity k j.rep m.rep p.rep * fusionMultiplicity k i.rep p.rep r.rep) := by
    intro i j m r
    apply Units.ext
    have := amv_equation k θ hr.1 (fun x => twistScalar k θ x.rep)
      (fun x => (twistScalar_smul_id k θ (hb x)).symm) i j m r
    simpa [T, Units.coe_prod] using this
  have key := (ModularData.orderOf_pos_and_isIntegral_pow_five_div_of_amv
    (N := fun x y z : SimpleClass C => fusionMultiplicity k x.rep y.rep z.rep)
    (dual := SimpleClass.dual k) (one := SimpleClass.unit C k)
    (d := fun x => ribbonScalarDim k θ x.rep) (T := T)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.rep y.rep z.rep)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.rep)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1) hamv hδ a).1
  refine ⟨orderOf (T a), key, ?_⟩
  have hpow : ((T a) ^ orderOf (T a) : kˣ).val = 1 := by rw [pow_orderOf_eq_one]; rfl
  rwa [Units.val_pow_eq_pow_val] at hpow

end Vafa

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)]

/-- The S-matrix of a modular category over `ℂ`, divided by a square root `D` of the sum of
the squares of the dimensions of the simple objects, is unitary.  Both signs of the square
root are allowed. -/
theorem IsModular.inv_smul_sMatrix_mem_unitaryGroup {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) {D : ℂ}
    (hD : D ^ 2 = ∑ x : SimpleClass C, ribbonScalarDim ℂ θ x.rep ^ 2) :
    D⁻¹ • sMatrix ℂ θ ∈ Matrix.unitaryGroup (SimpleClass C) ℂ := by
  have := h.1.1
  have hr : IsRibbon θ := h.1.2
  exact ModularData.inv_smul_S_mem_unitaryGroup
    (N := fun x y z : SimpleClass C => fusionMultiplicity ℂ x.rep y.rep z.rep)
    (dual := SimpleClass.dual ℂ) (one := SimpleClass.unit C ℂ)
    (d := fun x => ribbonScalarDim ℂ θ x.rep)
    (h.isUnit_det_sMatrix ℂ) (SimpleClass.dual_involutive ℂ) (SimpleClass.fusionCoeff_dual_unit ℂ)
    (SimpleClass.fusionCoeff_dual_frobenius ℂ) (fun x y z => fusionCoeff_comm ℂ x.rep y.rep z.rep)
    (sMatrix_mul_sMatrix ℂ θ hr.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (fun x => ribbonScalarDim_ne_zero ℂ θ x.rep)
    (hr.ribbonScalarDim_dual_out ℂ) (ribbonScalarDim_unit_out ℂ θ hr.1) hD

end Complex

end CatLib.TensorCategory
