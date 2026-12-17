/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:20:15 +08:00
-/
module

public import CatLib.HopfAlgebra.Weak.Basic

/-! # When is a weak bialgebra an ordinary one?

EGNO Exercise 7.23.2(ii). Contracting the middle leg of the weak unit
identity gives the strong unit identity when ε is multiplicative. In the
other direction, substituting 1 for the middle factor of (7.85) suffices.
Nontriviality is needed only for ε(1) = 1, since the zero algebra with
its zero coalgebra satisfies the weak axioms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open TensorProduct Coalgebra WeakBialgebra
set_option backward.isDefEq.respectTransparency false
variable {k A : Type*} [Field k] [Ring A] [Algebra k A] [Coalgebra k A]
local notation "Δ" => Coalgebra.comul (R := k) (A := A)
local notation "ε" => Coalgebra.counit (R := k) (A := A)

namespace WeakBialgebra

/-- Applying the counit to the second tensor factor. -/
def contractRight (k A : Type*) [Field k] [Ring A] [Algebra k A] [Coalgebra k A] :
    A ⊗[k] A →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).lTensor A

theorem contractRight_comul (x : A) : contractRight k A ((Δ) x) = x := by
  simp only [contractRight, LinearMap.comp_apply, lTensor_counit_comul,
    LinearEquiv.coe_coe, rid_tmul, one_smul]

/-- The weak unit identity after applying id ⊗ ε ⊗ id. -/
theorem contractRight_product (hm : ∀ x y : A, (ε) (x * y) = (ε) x * (ε) y)
    (p q : A ⊗[k] A) :
    (contractRight k A).rTensor A
        ((p ⊗ₜ[k] 1) * (TensorProduct.assoc k A A A).symm (1 ⊗ₜ[k] q)) =
      contractRight k A p ⊗ₜ[k] TensorProduct.lid k A ((ε).rTensor A q) := by
  induction p using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [add_tmul, add_mul, map_add, ha, hb]
  | tmul x y =>
    induction q using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [tmul_add, mul_add, map_add, ha, hb]
    | tmul u v =>
      simp only [assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        LinearMap.rTensor_tmul, contractRight, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe, rid_tmul, lid_tmul, hm, smul_tmul', tmul_smul, mul_smul]
      rw [smul_comm]

theorem target_of_comul_one (hu : (Δ) 1 = 1) (x : A) :
    target k A x = algebraMap k A ((ε) x) := by
  rw [target_apply, hu, one_mul, LinearMap.rTensor_tmul, lid_tmul, Algebra.algebraMap_eq_smul_one]

theorem source_of_comul_one (hu : (Δ) 1 = 1) (x : A) :
    source k A x = algebraMap k A ((ε) x) := by
  rw [source_apply, hu, mul_one, LinearMap.lTensor_tmul, rid_tmul, Algebra.algebraMap_eq_smul_one]

end WeakBialgebra

namespace IsWeakBialgebra
variable (h : IsWeakBialgebra k A)

include h in
theorem counit_mul_of_comul_one (hu : (Δ) 1 = 1) (x y : A) :
    (ε) (x * y) = (ε) x * (ε) y := by
  simpa only [hu, Algebra.TensorProduct.one_def, counitPair_tmul, mul_one, one_mul] using
    h.counit_mul x 1 y

include h in
theorem comul_one_of_counit_mul (hm : ∀ x y : A, (ε) (x * y) = (ε) x * (ε) y) :
    (Δ) 1 = 1 := by
  have e := congrArg ((contractRight k A).rTensor A) h.comul_one_left
  have hc : contractRight k A ∘ₗ (Δ) = LinearMap.id := LinearMap.ext contractRight_comul
  rw [← LinearMap.rTensor_comp_apply, hc, contractRight_product hm, contractRight_comul,
    rTensor_counit_comul, lid_tmul, one_smul] at e
  simpa only [LinearMap.rTensor_id, LinearMap.id_apply, Algebra.TensorProduct.one_def] using e

include h in
theorem comul_one_iff_counit_mul :
    (Δ) 1 = 1 ↔ ∀ x y : A, (ε) (x * y) = (ε) x * (ε) y :=
  ⟨h.counit_mul_of_comul_one, h.comul_one_of_counit_mul⟩

theorem counit_one_of_comul_one [Nontrivial A] (hu : (Δ) 1 = 1) : (ε) 1 = 1 := by
  have e := contractRight_comul (k := k) (1 : A)
  rw [hu, Algebra.TensorProduct.one_def] at e
  apply (algebraMap k A).injective
  rw [map_one (algebraMap k A), Algebra.algebraMap_eq_smul_one]
  exact e

/-- A weak bialgebra with unital coproduct gives an ordinary bialgebra. -/
@[instance_reducible] def toBialgebra [Nontrivial A] (hu : (Δ) 1 = 1) : Bialgebra k A :=
  Bialgebra.mk' k A (counit_one_of_comul_one hu) (h.counit_mul_of_comul_one hu _ _) hu
    (h.comul_mul _ _)

end IsWeakBialgebra

/-- The original coproduct, counit and antipode give an ordinary Hopf algebra. -/
@[instance_reducible] def IsWeakHopfAlgebra.toHopfAlgebra [Nontrivial A] {S : A →ₗ[k] A}
    (h : IsWeakHopfAlgebra k A S) (hu : (Δ) 1 = 1) : HopfAlgebra k A where
  toBialgebra := h.1.toBialgebra hu
  antipode := S
  mul_antipode_rTensor_comul := LinearMap.ext fun x =>
    (h.2.antipode_mul_id x).trans (source_of_comul_one hu x)
  mul_antipode_lTensor_comul := LinearMap.ext fun x =>
    (h.2.id_mul_antipode x).trans (target_of_comul_one hu x)

end CatLib
