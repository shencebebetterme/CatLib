/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:57:13 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Dual
public import Mathlib.LinearAlgebra.Coevaluation

/-! # The evaluation and coevaluation of a right comodule are colinear (EGNO 5.3.8) -/

@[expose] public section
noncomputable section
namespace CatLib.RightCoaction
open Coalgebra HopfAlgebra Module TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k V H : Type*} [Field k] [AddCommGroup V] [Module k V]

section
variable [AddCommGroup H] [Module k H] [Coalgebra k H] (ρ : RightCoaction k H V)

/-- The coproduct of a matrix coefficient follows by contracting coassociativity. -/
theorem comul_contractLeft (φ : Dual k V) (x : V) :
    comul (R := k) (CatLib.contractLeft H φ (ρ.coact x)) =
      (CatLib.contractLeft H φ ∘ₗ ρ.coact).rTensor H (ρ.coact x) := by
  rw [← CatLib.contractLeft_lTensor]
  have h := LinearMap.congr_fun ρ.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [← h]
  generalize ρ.coact x = t
  induction t with
  | tmul y a =>
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply]
    generalize ρ.coact y = u
    induction u with
    | tmul z b => simp [TensorProduct.smul_tmul']
    | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
  | add z w hz hw => simp only [map_add, hz, hw]

theorem counit_contractLeft (φ : Dual k V) (x : V) :
    Coalgebra.counit (R := k) (CatLib.contractLeft H φ (ρ.coact x)) = φ x := by
  rw [← CatLib.contractLeft_lTensor,
    show (Coalgebra.counit (R := k)).lTensor V (ρ.coact x) = x ⊗ₜ[k] (1 : k) from
      LinearMap.congr_fun ρ.counit x]
  simp

omit [Coalgebra k H] in
theorem sum_basis_contractLeft {ι : Type*} [Fintype ι] (b : Basis ι k V) (t : V ⊗[k] H) :
    ∑ i, b i ⊗ₜ[k] CatLib.contractLeft H (b.coord i) t = t := by
  induction t with
  | tmul v a =>
    simp only [CatLib.contractLeft_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    exact congrArg (fun w => w ⊗ₜ[k] a) (b.sum_repr v)
  | add t u ht hu => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ht, hu]

end

variable [Ring H] [HopfAlgebra k H] [FiniteDimensional k V] (ρ : RightCoaction k H V)

local notation "dρ" => ρ.dualOf (antipode k) (LinearMap.congr_fun comul_antipode_reverse)
  counit_antipode

omit [FiniteDimensional k V] in
private theorem contractLeft_eq (φ : Dual k V) (t : V ⊗[k] H) :
    CatLib.contractLeft H φ t = TensorProduct.lid k H (φ.rTensor H t) := by
  induction t <;> simp_all

private theorem dual_contract (φ : Dual k V) (x : V) :
    CatLib.contractLeft H (Dual.eval k V x) ((dρ).coact φ) =
      antipode k (CatLib.contractLeft H φ (ρ.coact x)) := by
  rw [contractLeft_eq, contractLeft_eq, dualOf_eval]

/-- On the evaluation tensor the two coefficients multiply in the order S(a) b. -/
private theorem contract_combine (φ : Dual k V) (t : V ⊗[k] H) :
    TensorProduct.lid k H ((_root_.contractLeft k V).rTensor H (combine ((dρ).coact φ) t)) =
      LinearMap.mul' k H ((antipode k).rTensor H
        ((CatLib.contractLeft H φ ∘ₗ ρ.coact).rTensor H t)) := by
  induction t with
  | tmul x a =>
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mul'_apply]
    rw [← dual_contract]
    generalize (dρ).coact φ = u
    induction u with
    | tmul ψ b => simp
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, add_mul, hz, hw]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The first antipode identity makes evaluation a comodule morphism. -/
theorem isColinear_evaluation : IsColinear ((dρ).tensor ρ) (unit k H) (_root_.contractLeft k V) := by
  intro t
  induction t with
  | tmul φ x =>
    apply (TensorProduct.lid k H).injective
    rw [tensor_coact_tmul, contract_combine, ← comul_contractLeft,
      mul_antipode_rTensor_comul_apply, counit_contractLeft, Algebra.algebraMap_eq_smul_one]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

/-- Matrix coefficients test equality after identifying a tensor with an endomorphism. -/
private def test (φ : Dual k V) (x : V) : Dual k (V ⊗[k] Dual k V) :=
  φ ∘ₗ LinearMap.applyₗ (R := k) x ∘ₗ (dualTensorHomEquiv k V V).toLinearMap ∘ₗ
    (TensorProduct.comm k V (Dual k V)).toLinearMap

private theorem test_tmul (φ : Dual k V) (x y : V) (ψ : Dual k V) :
    test φ x (y ⊗ₜ[k] ψ) = φ y * ψ x := by
  change φ (ψ x • y) = _
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem test_coeval (φ : Dual k V) (x : V) :
    test φ x (coevaluation k V 1) = φ x := by
  rw [coevaluation_apply_one, map_sum]
  let b := Basis.ofVectorSpace k V
  change ∑ i, φ (b.coord i x • b i) = φ x
  rw [← map_sum]
  exact congrArg φ (b.sum_repr x)

private theorem test_combine (φ : Dual k V) (x : V) (z : V ⊗[k] H) (t : Dual k V ⊗[k] H) :
    CatLib.contractLeft H (test φ x) (combine z t) =
      CatLib.contractLeft H φ z * CatLib.contractLeft H (Dual.eval k V x) t := by
  induction z with
  | tmul y a =>
    induction t with
    | tmul ψ b =>
      simp [test_tmul, mul_smul]
      exact smul_comm _ _ _
    | add v w hv hw => simp only [map_add, mul_add, hv, hw]
  | add v w hv hw => simp only [map_add, LinearMap.add_apply, add_mul, hv, hw]

private theorem test_ext {z w : (V ⊗[k] Dual k V) ⊗[k] H}
    (h : ∀ φ x, CatLib.contractLeft H (test φ x) z = CatLib.contractLeft H (test φ x) w) :
    z = w := by
  apply finiteRational.contract_ext
  intro f
  apply (TensorProduct.comm k V (Dual k V)).injective
  apply (dualTensorHomEquiv k V V).injective
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro φ
  rw [map_sub]
  change test φ x (finiteRational.contract _ f z) - test φ x (finiteRational.contract _ f w) = 0
  rw [apply_contract, apply_contract, ← contractLeft_eq, ← contractLeft_eq, h, sub_self]

/-- The second antipode identity makes the coevaluation tensor invariant. -/
theorem isColinear_coevaluation : IsColinear (unit k H) (ρ.tensor (dρ)) (coevaluation k V) := by
  suffices h : (coevaluation k V).rTensor H ∘ₗ (unit k H).coact =
      (ρ.tensor (dρ)).coact ∘ₗ coevaluation k V from LinearMap.congr_fun h
  apply LinearMap.ext_ring
  apply test_ext
  intro φ x
  simp only [LinearMap.comp_apply, unit_coact, LinearMap.rTensor_tmul,
    CatLib.contractLeft_tmul, test_coeval]
  let b := Basis.ofVectorSpace k V
  have h := mul_antipode_lTensor_comul_apply (R := k) (CatLib.contractLeft H φ (ρ.coact x))
  rw [counit_contractLeft, Algebra.algebraMap_eq_smul_one, comul_contractLeft,
    ← sum_basis_contractLeft b (ρ.coact x)] at h
  rw [← h, coevaluation_apply_one]
  simp only [map_sum, tensor_coact_tmul, test_combine, dual_contract, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mul'_apply]
  rfl

end CatLib.RightCoaction
