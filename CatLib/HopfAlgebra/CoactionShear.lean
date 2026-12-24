/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:20:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra

/-! # Shearing the tensor product of a comodule and a module

For a right coaction and left action the operator x ⊗ v ↦ x₀ ⊗ x₁v
has inverse obtained by acting with the antipode. Neither space needs
to be finite-dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightCoaction
open Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H M V : Type*} [Field k] [Ring H]
  [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V]

section
variable [Bialgebra k H] (ρ : H →ₐ[k] Module.End k V) (δ : RightCoaction k H M)

/-- Apply a linear endomorphism of the coefficient space, then act on the
module vector without interchanging the tensor factors. -/
def actOnSecond (s : H →ₗ[k] H) : Module.End k (M ⊗[k] V) :=
  (TensorProduct.lift (ρ.toLinearMap ∘ₗ s)).lTensor M ∘ₗ
    (TensorProduct.assoc k M H V).toLinearMap ∘ₗ δ.coact.rTensor V

theorem actOnSecond_tmul (s : H →ₗ[k] H) (x : M) (z : V) :
    actOnSecond ρ δ s (x ⊗ₜ[k] z) =
      ((LinearMap.applyₗ (R := k) z ∘ₗ ρ.toLinearMap ∘ₗ s).lTensor M)
        (δ.coact x) := by
  rw [actOnSecond, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  generalize δ.coact x = t
  induction t with
  | tmul a b => rfl
  | add t u ht hu => simp only [TensorProduct.add_tmul, map_add, ht, hu]

/-- A convolution cancellation of coefficients becomes a cancellation
of operators, by the coaction equations. -/
theorem actOnSecond_cancel (s t : H →ₗ[k] H)
    (h : LinearMap.mul' k H ∘ₗ TensorProduct.map s t ∘ₗ comul =
      Algebra.linearMap k H ∘ₗ Coalgebra.counit) :
    actOnSecond ρ δ s ∘ₗ actOnSecond ρ δ t = LinearMap.id := by
  refine TensorProduct.ext' fun x z => ?_
  let eval := LinearMap.applyₗ (R := k) z ∘ₗ ρ.toLinearMap
  let m := eval ∘ₗ LinearMap.mul' k H ∘ₗ TensorProduct.map s t
  have step (p : M ⊗[k] H) :
      actOnSecond ρ δ s ((eval ∘ₗ t).lTensor M p) =
        m.lTensor M (TensorProduct.assoc k M H H (δ.coact.rTensor H p)) := by
    induction p with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul y b =>
      rw [LinearMap.lTensor_tmul, actOnSecond_tmul, LinearMap.rTensor_tmul]
      generalize δ.coact y = q
      induction q with
      | add a c ha hc => simp only [map_add, TensorProduct.add_tmul, ha, hc]
      | tmul w a =>
        change w ⊗ₜ[k] (ρ (s a) (ρ (t b) z)) = w ⊗ₜ[k] (ρ (s a * t b) z)
        rw [map_mul]
        rfl
  rw [LinearMap.comp_apply, actOnSecond_tmul]
  change actOnSecond ρ δ s ((eval ∘ₗ t).lTensor M (δ.coact x)) = x ⊗ₜ[k] z
  rw [step]
  have coassoc := LinearMap.congr_fun δ.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at coassoc
  rw [coassoc, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have hm : m ∘ₗ comul = LinearMap.toSpanSingleton k V z ∘ₗ Coalgebra.counit := by
    simp only [m, LinearMap.comp_assoc, h]
    refine LinearMap.ext fun a => ?_
    change ρ (algebraMap k H (Coalgebra.counit (R := k) a)) z = Coalgebra.counit (R := k) a • z
    rw [AlgHom.commutes]
    rfl
  rw [hm, LinearMap.lTensor_comp, LinearMap.comp_apply]
  have hc : (Coalgebra.counit (R := k)).lTensor M (δ.coact x) = x ⊗ₜ[k] (1 : k) :=
    LinearMap.congr_fun δ.counit x
  rw [hc, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul]

end

variable [HopfAlgebra k H] (ρ : H →ₐ[k] Module.End k V) (δ : RightCoaction k H M)

def shear : M ⊗[k] V ≃ₗ[k] M ⊗[k] V :=
  LinearEquiv.ofLinearMap (actOnSecond ρ δ LinearMap.id) (actOnSecond ρ δ (antipode k))
    (actOnSecond_cancel ρ δ _ _ (mul_antipode_lTensor_comul (R := k)))
    (actOnSecond_cancel ρ δ _ _ (mul_antipode_rTensor_comul (R := k)))

theorem shear_tmul (x : M) (v : V) :
    shear ρ δ (x ⊗ₜ[k] v) =
      (LinearMap.applyₗ (R := k) v ∘ₗ ρ.toLinearMap).lTensor M (δ.coact x) :=
  actOnSecond_tmul ρ δ LinearMap.id x v

end CatLib.RightCoaction
