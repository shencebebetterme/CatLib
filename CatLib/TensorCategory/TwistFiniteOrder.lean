/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.Data.TwistOrder
public import CatLib.Modular.Vafa.Properties
public import CatLib.TensorCategory.SMatrixSymmetry
public import CatLib.TensorCategory.TwistScalar.Properties
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section
open CatLib
/-! # Vafa's theorem and integrality for a pre-modular category -/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The dimension of a simple object of a pre-modular category over an algebraically closed
field is integral over `ℤ`. -/
theorem IsPremodular.isIntegral_ribbonScalarDim {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (x : SimpleClass C) : IsIntegral ℤ (ribbonScalarDim k θ x.rep) := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have := Fintype.ofFinite (SimpleClass C)
  exact ModularData.isIntegral_dim
    (N := fun x y z : SimpleClass C => fusionMultiplicity k x.rep y.rep z.rep)
    (one := SimpleClass.unit C k) (S := sMatrix k θ)
    (sMatrix_mul_sMatrix k θ h.2.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (ribbonScalarDim_unit_out k θ h.2.1) x

/-- The entries of the S-matrix of a pre-modular category over an algebraically closed field
are integral over `ℤ`. -/
theorem IsPremodular.isIntegral_sMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (x y : SimpleClass C) : IsIntegral ℤ (sMatrix k θ x y) := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have := Fintype.ofFinite (SimpleClass C)
  have hd : ∀ x : SimpleClass C, ribbonScalarDim k θ x.rep ≠ 0 := fun x =>
    ribbonScalarDim_ne_zero k θ x.rep
  have h1 := ModularData.isIntegral_S_div_dim
    (N := fun x y z : SimpleClass C => fusionMultiplicity k x.rep y.rep z.rep)
    (one := SimpleClass.unit C k) (S := sMatrix k θ) (d := fun x => ribbonScalarDim k θ x.rep)
    (sMatrix_mul_sMatrix k θ h.2.1) (sMatrix_unit_right k θ) hd x y
  have h2 := (h.isIntegral_ribbonScalarDim k x).mul h1
  rwa [mul_div_cancel₀ _ (hd x)] at h2

variable [CharZero k]

/-- **Vafa's theorem** for a pre-modular category over an algebraically closed field of
characteristic zero: the twist of the chosen representative of every class of simple objects is
a root of unity. -/
theorem IsPremodular.isOfFinOrder_twistScalar {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (a : SimpleClass C) : IsOfFinOrder (twistScalar k θ a.rep) := by
  have := h.1
  have hr : IsRibbon θ := h.2
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have := Fintype.ofFinite (SimpleClass C)
  have hb := fun z : SimpleClass C => AdmitsLocallyFinite.bijective_algebraMap_end k z.rep
  let T : SimpleClass C → kˣ := fun x => Units.mk0 _ (twistScalar_out_ne_zero k θ x)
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
  have hfrob := SimpleClass.fusionCoeff_dual_frobenius k (C := C)
  have hmul := ModularData.dim_mul_dim_eq_sum
    (N := fun x y z : SimpleClass C => fusionMultiplicity k x.rep y.rep z.rep)
    (one := SimpleClass.unit C k) (S := sMatrix k θ)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (ribbonScalarDim_unit_out k θ hr.1)
  have hD : ∑ x : SimpleClass C, ribbonScalarDim k θ x.rep ^ 2 ≠ 0 :=
    ModularData.sum_dim_sq_ne_zero_of_charZero
      (N := fun x y z : SimpleClass C => fusionMultiplicity k x.rep y.rep z.rep)
      (dual := SimpleClass.dual k) (one := SimpleClass.unit C k)
      (SimpleClass.dual_involutive k) hfrob (fun x y z => fusionCoeff_comm k x.rep y.rep z.rep)
      hmul (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
  have key := (ModularData.orderOf_pos_and_isIntegral_div_of_amv
    (N := fun x y z : SimpleClass C => fusionMultiplicity k x.rep y.rep z.rep)
    (dual := SimpleClass.dual k) (d := fun x => ribbonScalarDim k θ x.rep) (T := T)
    hfrob hmul (hr.ribbonScalarDim_dual_out k) (h.isIntegral_ribbonScalarDim k) hamv a
    (mul_ne_zero (pow_ne_zero 2 hD) (ribbonScalarDim_ne_zero k θ a.rep))).1
  have hfin : IsOfFinOrder (T a) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨orderOf (T a), key, pow_orderOf_eq_one (T a)⟩
  exact (Units.isOfFinOrder_val (u := T a)).mpr hfin

/-- In characteristic zero the entries of the S-matrix of a pre-modular category are algebraic
numbers. -/
theorem IsPremodular.isAlgebraic_sMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ)
    (x y : SimpleClass C) : IsAlgebraic ℚ (sMatrix k θ x y) :=
  ((h.isIntegral_sMatrix k x y).tower_top (A := ℚ)).isAlgebraic

end CatLib.TensorCategory
