/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:33:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import CatLib.HopfAlgebra.FiniteModuleRep.Dual

/-!
# Inverse antipode and rigidity (EGNO Corollary 5.3.7(ii))

The dual action twisted by the inverse antipode gives EGNO's right dual,
called the left dual by Mathlib. Applying the ordinary antipode dual to
this representation recovers the original action under the canonical
bidual isomorphism. Thus the pairing from part (i) transports to a pairing
in the opposite order.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    (h : HasBijectiveAntipode k A)

namespace HasBijectiveAntipode

/-- The inverse antipode as a linear equivalence. -/
def inverse : A ≃ₗ[k] A := (LinearEquiv.ofBijective (antipode k) h).symm

@[simp] theorem inverse_antipode (a : A) : h.inverse (antipode k a) = a :=
  (LinearEquiv.ofBijective (antipode k) h).symm_apply_apply a

@[simp] theorem antipode_inverse (a : A) : antipode k (h.inverse a) = a :=
  (LinearEquiv.ofBijective (antipode k) h).apply_symm_apply a

@[simp] theorem inverse_one : h.inverse 1 = 1 := by
  exact h.1 ((h.antipode_inverse 1).trans antipode_one.symm)

theorem inverse_mul (a b : A) : h.inverse (a * b) = h.inverse b * h.inverse a := by
  apply h.1
  rw [antipode_inverse, antipode_mul_antidistrib, antipode_inverse, antipode_inverse]

end HasBijectiveAntipode

namespace FiniteModuleRep
variable (X : FiniteModuleRep k A)

/-- The right dual of a representation in EGNO's convention. -/
def inverseDual : FiniteModuleRep k A :=
  dualOf X h.inverse.toLinearMap h.inverse_one h.inverse_mul

@[simp] theorem inverseDual_ρ_apply (a : A) (φ : Module.Dual k X.V) (x : X.V) :
    (show Module.Dual k X.V from (inverseDual h X).ρ a φ) x = φ (X.ρ (h.inverse a) x) := rfl

/-- Evaluation into the bidual intertwines the actions because the two
antipodes cancel. -/
def bidualIso : X ≅ dual (inverseDual h X) :=
  isoMk (Module.evalEquiv k X.V).toModuleIso (fun a x => by
    apply LinearMap.ext
    intro φ
    change (show Module.Dual k X.V from φ) (X.ρ a x) =
      (show Module.Dual k X.V from φ) (X.ρ (h.inverse (antipode k a)) x)
    rw [h.inverse_antipode])

/-- Apply the pairing from part (i) to the inverse-antipode dual. -/
@[instance_reducible] def inverseExactPairing : ExactPairing (inverseDual h X) X :=
  exactPairingCongrRight (bidualIso h X)

/-- Evaluation is the usual application of a functional to a vector. -/
theorem inverseEvaluation_apply (x : X.V) (φ : Module.Dual k X.V) :
    letI := inverseExactPairing h X
    (ε_ (inverseDual h X) X).hom.hom (x ⊗ₜ[k] φ) = (show k from φ x) := rfl

/-- Coevaluation is the ordinary copairing, with the functional first. -/
theorem coevaluation_dual (V : Type*) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] :
    TensorProduct.map LinearMap.id (Module.evalEquiv k V).symm.toLinearMap ∘ₗ
        coevaluation k (Module.Dual k V) =
      (TensorProduct.comm k V (Module.Dual k V)).toLinearMap ∘ₗ coevaluation k V := by
  apply LinearMap.ext_ring
  apply (dualTensorHomEquiv k V V).injective
  apply LinearMap.ext
  intro x
  let B := Module.Basis.ofVectorSpace k V
  let D := Module.Basis.ofVectorSpace k (Module.Dual k V)
  simp only [LinearMap.comp_apply, coevaluation_apply_one, map_sum, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, LinearMap.id_apply,
    LinearMap.sum_apply, dualTensorHomEquiv_tmul]
  refine Eq.trans ?_ (B.sum_repr x).symm
  apply (Module.evalEquiv k V).injective
  apply LinearMap.ext
  intro φ
  have h := LinearMap.congr_fun (D.sum_repr φ) x
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Module.apply_evalEquiv_symm_apply, smul_eq_mul]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  simpa only [Module.Basis.coord_apply, mul_comm] using h

/-- The transported coevaluation is the canonical tensor with reversed factors. -/
theorem inverseCoevaluation_apply (r : k) :
    letI := inverseExactPairing h X
    (η_ (inverseDual h X) X).hom.hom r =
      TensorProduct.comm k X.V (Module.Dual k X.V) (coevaluation k X.V r) :=
  LinearMap.congr_fun (coevaluation_dual X.V) r

/-- EGNO 5.3.7(ii). No dimension bound on the Hopf algebra is needed. -/
@[instance_reducible] def rigidCategory : RigidCategory (FiniteModuleRep k A) where
  leftDual Y := { leftDual := inverseDual h Y, exact := inverseExactPairing h Y }

end FiniteModuleRep
end CatLib
