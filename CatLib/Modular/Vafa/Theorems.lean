/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.TwistOrderCenter
public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# The Anderson-Moore-Vafa theorem: proof

Proof of the statement of `CatLib.TensorCategory.AndersonMooreVafa.Statements`.  The twists are roots
of unity by Vafa's theorem (`CatLib.TensorCategory.IsPremodular.isOfFinOrder_twistScalar`); the bound on
their orders is `CatLib.TensorCategory.IsPremodular.isIntegral_pow_five_div_sq_orderOf_twistScalar`, which
rests on the Drinfeld centre; the relation `(S T)^3 = τ S^2` is
`ModularData.dualS_mul_twist_pow_three`, and the bound on the order of `τ / √D` follows from
its determinant (`ModularData.isOfFinOrder_div_and_isIntegral_of_pow_three`).
-/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- The Anderson-Moore-Vafa theorem: in a pre-modular category over an algebraically closed
field of characteristic zero the twists are roots of unity of order dividing `D^2 √D`, and in a
modular category `τ / √D` is a root of unity of order dividing `4 D^2 √D N`.

Route: part (ii) follows the source: the determinant of `(S T)^3 = τ S^2`
(`ModularData.dualS_mul_twist_pow_three`) with `S^4 = D^2` (`ModularData.dualS_pow_four`) bounds the
order of `τ / √D` by part (i) (`ModularData.isOfFinOrder_div_and_isIntegral_of_pow_three`). Part (i)
departs from the source. The source sums the Anderson-Moore-Vafa equations
(`CatLib.TensorCategory.amv_equation`) against the dimensions to get `D^2 d(m) ⊗ t(m) = 0`, which gives the
finite order (`CatLib.TensorCategory.IsPremodular.isOfFinOrder_twistScalar`), and then uses that `d(m)^2`
divides `D`, which is known for modular categories only. Here the same summation is carried out
against every character `χ` of the fusion ring in place of the dimensions
(`ModularData.isIntegral_sq_codegree_mul_div_orderOf_of_amv`): the order `n` of the twist of `m`
divides `f(χ)^2 χ(m)`, where `f(χ) = ∑ χ(x) χ(x*)` is the formal codegree. By a theorem of Ostrik
`f(χ)` divides `D` (`ModularData.codegree_ne_zero_and_isIntegral_div_codegree`, proved through the
modular data of the Drinfeld centre, `CatLib.TensorCategory.Center.isModular_pivotalTwist`, and the
multiplicities of the forgetful functor, `CenterInduction.forgetMult`), and the characters obtained
from the S-matrix of the centre along the embedding `CatLib.TensorCategory.Center.ofBraidedClass`
satisfy the second orthogonality relation `∑ χ(m) χ(m*) / f(χ) = 1`
(`ModularData.exists_finset_sum_mul_dual_div_codegree`). Together these give that `n^2` divides
`D^5` (`ModularData.isIntegral_pow_five_div_sq_orderOf_of_center`,
`CatLib.TensorCategory.IsPremodular.isIntegral_pow_five_div_sq_orderOf_twistScalar`), hence `n` divides `D^2 √D`
(`ModularData.isIntegral_sq_mul_sqrt_div_of_pow_five`). That `D` is nonzero is
`ModularData.sum_dim_sq_ne_zero_of_charZero`, and it is an algebraic integer by
`CatLib.TensorCategory.IsPremodular.isIntegral_ribbonScalarDim`. -/
theorem anderson_moore_vafa_proved
    {F : Type w} [Field F] [IsAlgClosed F] [CharZero F] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear F C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [AdmitsFusion F C] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsPremodular F θ) (r : F) (hr : r ^ 2 = globalDim F C) :
    (globalDim F C ≠ 0 ∧ IsAlgebraic ℚ (globalDim F C)) ∧
    (∀ j : SimpleClass C, IsOfFinOrder (twistScalar F θ j.rep) ∧
      IsIntegral ℤ (globalDim F C ^ 2 * r / (orderOf (twistScalar F θ j.rep) : F))) ∧
    (IsModular F θ →
      (Matrix.of (fun i j : SimpleClass C => sMatrix F θ (SimpleClass.dual F i) j) *
          Matrix.diagonal fun j : SimpleClass C => twistScalar F θ j.rep) ^ 3 =
        gaussSum F θ 1 •
          Matrix.of (fun i j : SimpleClass C => sMatrix F θ (SimpleClass.dual F i) j) ^ 2 ∧
      IsOfFinOrder (gaussSum F θ 1 / r) ∧
      IsIntegral ℤ (4 * (globalDim F C ^ 2 * r) * (Fintype.card (SimpleClass C) : F) /
        (orderOf (gaussSum F θ 1 / r) : F))) := by
  have hR : IsRibbon θ := hθ.2
  have hD : globalDim F C = ∑ a : SimpleClass C, ribbonScalarDim F θ a.rep ^ 2 :=
    hR.globalDim_eq_sum F
  have hmul := ModularData.dim_mul_dim_eq_sum
    (N := fun x y z : SimpleClass C => fusionMultiplicity F x.rep y.rep z.rep)
    (one := SimpleClass.unit C F) (S := sMatrix F θ)
    (sMatrix_mul_sMatrix F θ hR.1) (sMatrix_symm F θ) (sMatrix_unit_right F θ)
    (ribbonScalarDim_unit_out F θ hR.1)
  have hDne : globalDim F C ≠ 0 := by
    rw [hD]
    exact ModularData.sum_dim_sq_ne_zero_of_charZero
      (N := fun x y z : SimpleClass C => fusionMultiplicity F x.rep y.rep z.rep)
      (dual := SimpleClass.dual F) (one := SimpleClass.unit C F)
      (SimpleClass.dual_involutive F) (SimpleClass.fusionCoeff_dual_frobenius F)
      (fun x y z => fusionCoeff_comm F x.rep y.rep z.rep)
      hmul (hR.ribbonScalarDim_dual_out F) (ribbonScalarDim_unit_out F θ hR.1)
  have hDint : IsIntegral ℤ (globalDim F C) := by
    rw [hD]
    exact IsIntegral.sum _ fun a _ => (hθ.isIntegral_ribbonScalarDim F a).pow 2
  have hpart1 : ∀ j : SimpleClass C,
      IsIntegral ℤ (globalDim F C ^ 2 * r / (orderOf (twistScalar F θ j.rep) : F)) := by
    intro j
    refine ModularData.isIntegral_sq_mul_sqrt_div_of_pow_five hr ?_
    rw [hD]
    exact hθ.isIntegral_pow_five_div_sq_orderOf_twistScalar F j
  refine ⟨⟨hDne, (hDint.tower_top (A := ℚ)).isAlgebraic⟩,
    fun j => ⟨hθ.isOfFinOrder_twistScalar F j, hpart1 j⟩, fun hmod => ?_⟩
  have hE : Matrix.of (fun i j : SimpleClass C => sMatrix F θ (SimpleClass.dual F i) j) =
      sMatrix F θ * ModularData.dualMatrix F (SimpleClass.dual F) := by
    rw [← ModularData.dualMatrix_comm (SimpleClass.dual_involutive F) (hR.sMatrix_dual_dual F)]
    ext x y
    rw [ModularData.dualMatrix_mul_apply (SimpleClass.dual_involutive F), Matrix.of_apply]
  have hrel : (Matrix.of (fun i j : SimpleClass C => sMatrix F θ (SimpleClass.dual F i) j) *
      Matrix.diagonal fun j : SimpleClass C => twistScalar F θ j.rep) ^ 3 =
        gaussSum F θ 1 •
          Matrix.of (fun i j : SimpleClass C => sMatrix F θ (SimpleClass.dual F i) j) ^ 2 := by
    have hτ : gaussSum F θ 1 =
        ∑ a : SimpleClass C, twistScalar F θ a.rep * ribbonScalarDim F θ a.rep ^ 2 := by
      rw [hθ.gaussSum_eq_sum F]
      simp
    rw [hE, hτ]
    exact ModularData.dualS_mul_twist_pow_three (N := fun x y z : SimpleClass C =>
        fusionMultiplicity F x.rep y.rep z.rep) (dual := SimpleClass.dual F)
      (one := SimpleClass.unit C F)
      (d := fun x => ribbonScalarDim F θ x.rep) (θ := fun x => twistScalar F θ x.rep)
      (hmod.isUnit_det_sMatrix F) (SimpleClass.dual_involutive F)
      (SimpleClass.fusionCoeff_dual_unit F)
      (SimpleClass.fusionCoeff_dual_frobenius F)
      (fun x y z => fusionCoeff_comm F x.rep y.rep z.rep)
      (sMatrix_mul_sMatrix F θ hR.1) (sMatrix_symm F θ) (sMatrix_unit_right F θ)
      (hR.sMatrix_dual_dual F) (fun x => ribbonScalarDim_ne_zero F θ x.rep)
      (hR.ribbonScalarDim_dual_out F) (ribbonScalarDim_unit_out F θ hR.1)
      (hR.1.twistScalar_mul_twistScalar_mul_sMatrix F) (hR.twistScalar_dual_out F)
      (hR.1.twistScalar_unit_out F) (twistScalar_out_ne_zero F θ)
  have hpow : Matrix.of (fun i j : SimpleClass C => sMatrix F θ (SimpleClass.dual F i) j) ^ 4 =
      globalDim F C ^ 2 • (1 : Matrix (SimpleClass C) (SimpleClass C) F) := by
    rw [hE, hD]
    exact ModularData.dualS_pow_four (N := fun x y z : SimpleClass C =>
        fusionMultiplicity F x.rep y.rep z.rep) (dual := SimpleClass.dual F)
      (one := SimpleClass.unit C F) (d := fun x => ribbonScalarDim F θ x.rep)
      (hmod.isUnit_det_sMatrix F) (SimpleClass.dual_involutive F)
      (SimpleClass.fusionCoeff_dual_unit F)
      (SimpleClass.fusionCoeff_dual_frobenius F)
      (fun x y z => fusionCoeff_comm F x.rep y.rep z.rep)
      (sMatrix_mul_sMatrix F θ hR.1) (sMatrix_symm F θ) (sMatrix_unit_right F θ)
      (hR.sMatrix_dual_dual F) (fun x => ribbonScalarDim_ne_zero F θ x.rep)
      (hR.ribbonScalarDim_dual_out F) (ribbonScalarDim_unit_out F θ hR.1)
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit C F⟩
  exact ⟨hrel, ModularData.isOfFinOrder_div_and_isIntegral_of_pow_three hrel hpow hDne hr
    (fun j => hθ.isOfFinOrder_twistScalar F j) hpart1⟩

end CatLib.TensorCategory
