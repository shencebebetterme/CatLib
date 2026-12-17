/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:48:13 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.AntipodeMap
public import CatLib.TensorCategory.CoendReconstruction.Bialgebra

/-! # Evaluating the two antipode convolutions

The sum in the coproduct of a matrix coefficient becomes either the
evaluation form or the coevaluation vector on a pair of dual objects.
The coend relation then reduces each convolution to a coefficient of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] [∀ X, FiniteDimensional k (F.obj X)]

local notation "basis" => Module.Basis.ofVectorSpace k

section Pairing
variable (X Y : C) [ExactPairing X Y]

/-- In a dual basis the sum of the tensor forms is the evaluation form. -/
theorem sum_tensorForm_evaluation :
    ∑ i, tensorForm F Y X (fiberFormFlip F X Y (basis (F.obj X) i))
        ((basis (F.obj X)).coord i) = (F.map (ε_ X Y)).hom.dualMap (η F).hom := by
  apply tensorVector_ext F Y X
  intro y x
  rw [LinearMap.dualMap_apply]
  refine Eq.trans ?_ (fiberForm_eval F X Y y x)
  have h := congrArg (fiberForm F X Y y) ((basis (F.obj X)).sum_repr x)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  simp only [LinearMap.sum_apply, tensorForm_apply, fiberFormFlip_apply]
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h

/-- The corresponding sum of vectors is the image of the coevaluation. -/
theorem sum_tensorVector_coevaluation :
    ∑ i, (μ F X Y).hom (basis (F.obj X) i ⊗ₜ[k]
        (fiberForm F X Y).symm ((basis (F.obj X)).coord i)) =
      (F.map (η_ X Y)).hom ((ε F).hom (1 : k)) := by
  let e := (Functor.Monoidal.μIso F X Y).toLinearEquiv
  apply e.symm.injective
  apply (TensorProduct.congr (LinearEquiv.refl k (F.obj X)) (fiberForm F X Y)).injective
  change TensorProduct.map LinearMap.id (fiberForm F X Y).toLinearMap (e.symm
    (∑ i, e (basis (F.obj X) i ⊗ₜ[k] (fiberForm F X Y).symm ((basis (F.obj X)).coord i)))) =
    TensorProduct.map LinearMap.id (fiberForm F X Y).toLinearMap
      ((mapExactPairing F X Y).coevaluation'.hom (1 : k))
  rw [fiberForm_coevaluation, coevaluation_apply_one]
  simp only [map_sum, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- Contract a functional and a vector against the unit cup. -/
theorem tensorForm_coevaluation (φ : Dual k (F.obj X)) (x : F.obj X) :
    tensorForm F X Y φ (fiberFormFlip F X Y x)
      ((F.map (η_ X Y)).hom ((ε F).hom (1 : k))) = φ x := by
  rw [← sum_tensorVector_coevaluation, map_sum]
  simp only [tensorForm_apply, fiberFormFlip_apply, LinearEquiv.apply_symm_apply]
  have h := congrArg φ ((basis (F.obj X)).sum_repr x)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h

end Pairing

variable [HasCoend (bifunctor F)]
local notation "Q" => Coend F

/-- Coefficients of the unit are scalar multiples of the unit coefficient. -/
theorem coeff_unit (φ : Dual k (F.obj (𝟙_ C))) (x : F.obj (𝟙_ C)) :
    coeff F (𝟙_ C) φ x = φ x • (1 : Q) := by
  apply evaluate_ext F
  intro a
  rw [evaluate_coeff, FiberEnd.app_unit, map_smul, map_smul, evaluate_one,
    smul_eq_mul, smul_eq_mul, mul_comm]

variable [RightRigidCategory C]

/-- EGNO (5.2) on the coend, with the antipode on the first tensor factor. -/
theorem mul_antipode_rTensor_comul :
    LinearMap.mul' k Q ∘ₗ (antipode F).rTensor Q ∘ₗ comul F =
      Algebra.linearMap k Q ∘ₗ Coalgebra.counit (R := k) := by
  apply linear_ext F
  intro X φ x
  simp only [LinearMap.comp_apply, comul_coeff_of_basis F X (basis (F.obj X)),
    map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipode_coeff, coeff_mul_coeff,
    counit_coeff, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  let y := (fiberForm F X (Xᘁ)).symm φ
  let t := (μ F (Xᘁ) X).hom (y ⊗ₜ[k] x)
  have h := congrArg ((bilinear F (Xᘁ ⊗ X)).flip t) (sum_tensorForm_evaluation F X (Xᘁ))
  rw [map_sum] at h
  refine h.trans ?_
  change coeff F (Xᘁ ⊗ X) ((F.map (ε_ X (Xᘁ))).hom.dualMap (η F).hom) t = _
  rw [relation, coeff_unit]
  exact congrArg (fun a : k => a • (1 : Q))
    ((fiberForm_eval F X (Xᘁ) y x).symm.trans
      (LinearMap.congr_fun ((fiberForm F X (Xᘁ)).apply_symm_apply φ) x))

/-- EGNO (5.2) on the coend, with the antipode on the second tensor factor. -/
theorem mul_antipode_lTensor_comul :
    LinearMap.mul' k Q ∘ₗ (antipode F).lTensor Q ∘ₗ comul F =
      Algebra.linearMap k Q ∘ₗ Coalgebra.counit (R := k) := by
  apply linear_ext F
  intro X φ x
  simp only [LinearMap.comp_apply, comul_coeff_of_basis F X (basis (F.obj X)),
    map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipode_coeff, coeff_mul_coeff,
    counit_coeff, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  let ψ := tensorForm F X (Xᘁ) φ (fiberFormFlip F X (Xᘁ) x)
  have h := congrArg (bilinear F (X ⊗ Xᘁ) ψ) (sum_tensorVector_coevaluation F X (Xᘁ))
  rw [map_sum] at h
  refine h.trans ?_
  change coeff F (X ⊗ Xᘁ) ψ ((F.map (η_ X (Xᘁ))).hom ((ε F).hom (1 : k))) = _
  rw [← relation, coeff_unit, LinearMap.dualMap_apply]
  exact congrArg (fun a : k => a • (1 : Q)) (tensorForm_coevaluation F X (Xᘁ) φ x)

end CatLib.MatrixCoefficient
