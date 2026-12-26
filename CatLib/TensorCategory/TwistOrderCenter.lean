/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SphericalDimNeZero.Properties
public import CatLib.TensorCategory.Center.Averaging.ForgetMultiplicity.Properties
public import CatLib.TensorCategory.Center.EmbeddingClass.Properties
public import CatLib.Modular.Data.FormalCodegree
public import CatLib.Modular.Cyclotomic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The orders of the twists of a pre-modular category, through the centre

For a pre-modular category `C` over an algebraically closed field of characteristic zero, with
twist `θ` and `D = ∑ dim(X)^2`, the square of the order of the twist of a simple object divides
`D ^ 5` in the ring of algebraic integers
(`CatLib.TensorCategory.IsPremodular.isIntegral_pow_five_div_sq_orderOf_twistScalar`).  This is part (i) of
Corollary 8.18.2 of Etingof–Gelaki–Nikshych–Ostrik, squared.

The proof feeds the numerical theorem `ModularData.isIntegral_pow_five_div_sq_orderOf_of_center`
with the data of `C` and of its Drinfeld centre `Z(C)`: the Anderson–Moore–Vafa equations of the
twists (`CatLib.TensorCategory.amv_equation`), the modular data of `Z(C)` for the twist of its pivotal
structure (`CatLib.TensorCategory.DrinfeldCenter.isModular_pivotalTwist`), whose dimension is `D ^ 2`
(`CatLib.TensorCategory.DrinfeldCenter.categoryDim_eq_sq`), the multiplicities of the forgetful functor
`Z(C) ⥤ C` (`CenterInduction.forgetMult`) and the embedding of the classes of simple
objects of `C` in those of `Z(C)` given by the braiding (`CatLib.TensorCategory.DrinfeldCenter.ofBraidedClass`).
-/

open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a pre-modular category over an algebraically closed field of characteristic zero, the
square of the order of the twist of a simple object divides the fifth power of
`D = ∑ dim(X)^2` in the ring of algebraic integers. -/
theorem IsPremodular.isIntegral_pow_five_div_sq_orderOf_twistScalar [Fintype (SimpleClass C)]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) (m : SimpleClass C) :
    IsIntegral ℤ ((∑ a : SimpleClass C, ribbonScalarDim k θ a.rep ^ 2) ^ 5 /
      (orderOf (twistScalar k θ m.rep) : k) ^ 2) := by
  classical
  have hC : AdmitsFusion k C := h.1
  have hR : IsRibbon θ := h.2
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  let _ : PivotalStructure C := twistPivotal θ hR.1
  have hsph : TraceSpherical C := hR.isSpherical_twistPivotal
  have hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0 :=
    ChosenPivotal.categoryDim_out_ne_zero k
  have hZ : AdmitsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hC hdim
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_admits k _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hRZ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) := hmod.1.2
  -- the twists as units, and the Anderson–Moore–Vafa equations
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
    have := amv_equation k θ hR.1 (fun x => twistScalar k θ x.rep)
      (fun x => (twistScalar_smul_id k θ (hb x)).symm) i j m r
    simpa [T, Units.coe_prod] using this
  -- the dimension of the centre
  have hD : ∑ z : SimpleClass (DrinfeldCenter C),
      ribbonScalarDim k (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality) z.rep ^ 2 =
        (∑ a : SimpleClass C, ribbonScalarDim k θ a.rep ^ 2) ^ 2 := by
    have h1 := DrinfeldCenter.categoryDim_eq_sq k hC hdim
    unfold ChosenPivotal.categoryDim at h1
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h1
    have h2 : ∀ a : SimpleClass C, ribbonScalarDim k θ a.rep = ChosenPivotal.scalarRightDim k a.rep :=
      fun a => by rw [← ribbonScalarDim_pivotalTwist, hR.1.pivotalTwist_twistPivotal]
    simp only [ribbonScalarDim_pivotalTwist, h2]
    exact h1
  -- the embedding
  have hgmul' : ∀ (x y : SimpleClass C) (w : SimpleClass (DrinfeldCenter C)),
      w ∉ Set.range (DrinfeldCenter.ofBraidedClass k (C := C)) →
      fusionMultiplicity k (DrinfeldCenter.ofBraidedClass k x).rep
        (DrinfeldCenter.ofBraidedClass k y).rep w.rep = 0 := by
    intro x y w hw
    rw [DrinfeldCenter.fusionCoeff_out_ofBraidedClass]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right fun hc => hw ⟨c, hc⟩, mul_zero]
  have key := ModularData.isIntegral_pow_five_div_sq_orderOf_of_center
    (N := fun x y z : SimpleClass C => fusionMultiplicity k x.rep y.rep z.rep)
    (dual := SimpleClass.dual k) (one := SimpleClass.unit C k) (T := T)
    (M := fun x y z : SimpleClass (DrinfeldCenter C) => fusionMultiplicity k x.rep y.rep z.rep)
    (dualJ := SimpleClass.dual k) (oneJ := SimpleClass.unit (DrinfeldCenter C) k)
    (S := sMatrix k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (dJ := fun z => ribbonScalarDim k (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality) z.rep)
    (Fm := CenterInduction.forgetMult k) (g := DrinfeldCenter.ofBraidedClass k)
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.rep y.rep z.rep) hamv
    (hmod.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.rep y.rep z.rep)
    (sMatrix_mul_sMatrix k _ hRZ.1) (sMatrix_symm k _) (sMatrix_unit_right k _)
    (hRZ.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k _ x.rep)
    (hRZ.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k _ hRZ.1)
    (by rw [CenterInduction.forgetMult_unit, ite_eq_left rfl])
    (fun x hx => by rw [CenterInduction.forgetMult_unit, ite_eq_right hx])
    (CenterInduction.forgetMult_dual k) (CenterInduction.sum_fusionCoeff_mul_forgetMult k)
    (CenterInduction.sum_forgetMult_mul_forgetMult' k)
    (DrinfeldCenter.ofBraidedClass_injective k) (DrinfeldCenter.ofBraidedClass_unit k)
    (DrinfeldCenter.ofBraidedClass_dual k)
    (DrinfeldCenter.fusionCoeff_out_ofBraidedClass_ofBraidedClass k) hgmul' hD m
  have hord : orderOf (T m) = orderOf (twistScalar k θ m.rep) := (orderOf_units (y := T m)).symm
  rw [hord] at key
  exact key

end CatLib.TensorCategory
