/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The action of linear functionals on the coalgebra on its comodules.
-/
public import CatLib.HopfAlgebra.Comodule.Basic

@[expose] public section
/-! # Linear functionals acting on comodules -/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The action of a linear functional `φ` on `A` on a comodule `M`: the coaction followed by
`φ` on the second factor. -/
def act (φ : A →ₗ[k] k) (M : FDComod k A) : M →ₗ[k] M :=
  (TensorProduct.rid k M).toLinearMap ∘ₗ φ.lTensor M ∘ₗ M.coact

theorem act_apply (φ : A →ₗ[k] k) (M : FDComod k A) (m : M) :
    act φ M m = TensorProduct.rid k M (φ.lTensor M (M.coact m)) := rfl

theorem act_counit (M : FDComod k A) : act Coalgebra.counit M = LinearMap.id := by
  ext m
  rw [act_apply, counit_apply, TensorProduct.rid_tmul, one_smul, LinearMap.id_apply]

/-- The action of a functional commutes with comodule maps. -/
theorem act_comm (φ : A →ₗ[k] k) {M N : FDComod k A} (f : M ⟶ N) :
    Hom.toLinearMap f ∘ₗ act φ M = act φ N ∘ₗ Hom.toLinearMap f := by
  have h1 : Hom.toLinearMap f ∘ₗ (TensorProduct.rid k M).toLinearMap =
      (TensorProduct.rid k N).toLinearMap ∘ₗ (Hom.toLinearMap f).rTensor k := by
    apply TensorProduct.ext'
    intro m c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
      LinearMap.rTensor_tmul, map_smul]
  calc Hom.toLinearMap f ∘ₗ act φ M
      = (Hom.toLinearMap f ∘ₗ (TensorProduct.rid k M).toLinearMap) ∘ₗ φ.lTensor M ∘ₗ M.coact :=
        rfl
    _ = (TensorProduct.rid k N).toLinearMap ∘ₗ
          ((Hom.toLinearMap f).rTensor k ∘ₗ φ.lTensor M) ∘ₗ M.coact := by
        rw [h1]
        rfl
    _ = (TensorProduct.rid k N).toLinearMap ∘ₗ φ.lTensor N ∘ₗ
          ((Hom.toLinearMap f).rTensor A ∘ₗ M.coact) := by
        rw [LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
        rfl
    _ = act φ N ∘ₗ Hom.toLinearMap f := by
        rw [← Hom.comm f]
        rfl

/-- Acting by `ψ` and then by `φ` is acting by the convolution `a ↦ ∑ φ a₁ * ψ a₂`. -/
theorem act_comp_act (φ ψ : A →ₗ[k] k) (M : FDComod k A) :
    act φ M ∘ₗ act ψ M =
      act (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul) M := by
  have h1 : act φ M ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ ψ.lTensor M =
      (TensorProduct.rid k M).toLinearMap ∘ₗ (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor M ∘ₗ
        (TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A := by
    apply TensorProduct.ext'
    intro m a
    have key : ∀ t : M ⊗[k] A, TensorProduct.rid k M
        ((LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor M
          (TensorProduct.assoc k M A A (t ⊗ₜ[k] a))) =
        ψ a • TensorProduct.rid k M (φ.lTensor M t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m' a' =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.rid_tmul, smul_smul]
        rw [mul_comm]
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
    rw [key, act_apply]
  calc act φ M ∘ₗ act ψ M
      = (act φ M ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ ψ.lTensor M) ∘ₗ M.coact := rfl
    _ = (TensorProduct.rid k M).toLinearMap ∘ₗ
          (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor M ∘ₗ
            ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A ∘ₗ M.coact) := by
        rw [h1]
        rfl
    _ = act (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul) M := by
        have h2 : LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul =
            (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ) ∘ₗ Coalgebra.comul (R := k) (A := A) :=
          rfl
        rw [M.coassoc, act, h2]
        conv_rhs => rw [LinearMap.lTensor_comp]
        rfl

end FDComod
