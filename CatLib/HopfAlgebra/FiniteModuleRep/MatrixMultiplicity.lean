/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:38:39 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Multiplicity spaces for representations of an endomorphism algebra

Fix a rank-one projector `e ⊗ φ`. Its fixed space in a representation
of `End(W)` is the multiplicity space. Acting by rank-one maps
`w ⊗ φ` recovers the representation as a tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.MatrixMorita

open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {W : Type v} [Field k] [AddCommGroup W] [Module k W]
    (X : FiniteModuleRep k (Module.End k W)) (e : W) (φ : W →ₗ[k] k)

/-- Multiplicity space cut out by a rank-one projector. -/
def multiplicity : Submodule k X.V :=
  LinearMap.ker (X.ρ (φ.smulRight e) - 1)

theorem fixed (x : multiplicity X e φ) : X.ρ (φ.smulRight e) x.val = x.val :=
  sub_eq_zero.mp (show X.ρ (φ.smulRight e) x.val - x.val = 0 from x.property)

/-- Evaluate a multiplicity vector at a defining vector. -/
def assemble : multiplicity X e φ ⊗[k] W →ₗ[k] X.V :=
  TensorProduct.lift ((X.ρ.toLinearMap ∘ₗ (LinearMap.smulRightₗ φ)).flip ∘ₗ
    (multiplicity X e φ).subtype)

theorem assemble_tmul (x : multiplicity X e φ) (w : W) :
    assemble X e φ (x ⊗ₜ[k] w) = X.ρ (φ.smulRight w) x.val := rfl

/-- The evaluation map intertwines the two actions. -/
theorem assemble_intertwines (a : Module.End k W) (z : multiplicity X e φ ⊗[k] W) :
    assemble X e φ (a.lTensor _ z) = X.ρ a (assemble X e φ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x w =>
    have h : a * φ.smulRight w = φ.smulRight (a w) := by
      ext v
      exact a.map_smul _ _
    rw [LinearMap.lTensor_tmul, assemble_tmul, assemble_tmul, ← h, map_mul]
    rfl


/-- Project onto a coordinate in the multiplicity space. -/
def project (he : φ e = 1) (ψ : W →ₗ[k] k) : X.V →ₗ[k] multiplicity X e φ :=
  (X.ρ (ψ.smulRight e)).codRestrict _ fun x => by
    have mul : φ.smulRight e * ψ.smulRight e = ψ.smulRight e := by
      ext v
      simp [Module.End.mul_apply, he]
    change X.ρ (φ.smulRight e) (X.ρ (ψ.smulRight e) x) - X.ρ (ψ.smulRight e) x = 0
    rw [← Module.End.mul_apply, ← map_mul, mul, sub_self]

theorem project_assemble (he : φ e = 1) (ψ : W →ₗ[k] k) (x : multiplicity X e φ) (w : W) :
    project X e φ he ψ (assemble X e φ (x ⊗ₜ[k] w)) = ψ w • x := by
  have mul : ψ.smulRight e * φ.smulRight w = ψ w • φ.smulRight e := by
    ext v
    simp [Module.End.mul_apply, smul_smul, mul_comm]
  apply Subtype.ext
  change X.ρ (ψ.smulRight e) (X.ρ (φ.smulRight w) x.val) = ψ w • x.val
  rw [← Module.End.mul_apply, ← map_mul, mul, map_smul, LinearMap.smul_apply, fixed]

variable [FiniteDimensional k W]

/-- The inverse of evaluation, expanded in a basis and its dual. -/
def decompose (he : φ e = 1) : X.V →ₗ[k] multiplicity X e φ ⊗[k] W :=
  let b := Module.finBasis k W
  ∑ i, (TensorProduct.mk k (multiplicity X e φ) W).flip (b i) ∘ₗ project X e φ he (b.coord i)

theorem decompose_apply (he : φ e = 1) (x : X.V) :
    decompose X e φ he x =
      ∑ i, project X e φ he ((Module.finBasis k W).coord i) x ⊗ₜ[k] Module.finBasis k W i := by
  simp only [decompose, LinearMap.sum_apply]
  rfl

theorem decompose_assemble (he : φ e = 1) (z : multiplicity X e φ ⊗[k] W) :
    decompose X e φ he (assemble X e φ z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x w =>
    rw [decompose_apply]
    simp only [project_assemble, TensorProduct.smul_tmul, Module.Basis.coord_apply,
      ← TensorProduct.tmul_sum, Module.Basis.sum_repr]

theorem assemble_decompose (he : φ e = 1) (x : X.V) :
    assemble X e φ (decompose X e φ he x) = x := by
  let b := Module.finBasis k W
  have mul (i) : φ.smulRight (b i) * (b.coord i).smulRight e = (b.coord i).smulRight (b i) := by
    ext v
    simp [Module.End.mul_apply, he]
  have total : ∑ i, (b.coord i).smulRight (b i) = 1 := by
    ext v
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply]
    exact b.sum_repr v
  rw [decompose_apply, map_sum]
  change ∑ i, X.ρ (φ.smulRight (b i)) (X.ρ ((b.coord i).smulRight e) x) = x
  simp_rw [← Module.End.mul_apply, ← map_mul, mul]
  rw [← LinearMap.sum_apply, ← map_sum, total, map_one]
  rfl

/-- Every representation of an endomorphism algebra is a sum of copies
of the defining representation, canonically once the projector is chosen. -/
def multiplicityEquiv (he : φ e = 1) : multiplicity X e φ ⊗[k] W ≃ₗ[k] X.V :=
  LinearEquiv.ofLinearMap (assemble X e φ) (decompose X e φ he)
    (LinearMap.ext (assemble_decompose X e φ he))
    (LinearMap.ext (decompose_assemble X e φ he))

end CatLib.FiniteModuleRep.MatrixMorita
