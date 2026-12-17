/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:52:50 +08:00
-/
module

public import CatLib.RepresentationTheory.TangentCoefficient

/-! # The Leibniz rule for infinitesimal actions

The differential of an equivariant bilinear map is determined by the two
input actions. Specializing to pure tensors and evaluation gives the tensor
action and the conjugation action used in Chevalley's theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepresentationTheory.FunctionTangent
open Module TensorProduct
open scoped TensorProduct

variable {k G K V W U : Type*} [Field k] [Group G] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (ρ : Representation k G V) (σ : Representation k G W) (τ : Representation k G U)
    (t : FunctionTangent k G K) (l : K →ₗ[k] k)

omit [FiniteDimensional k W] [FiniteDimensional k U] in
private lemma expand (f : V →ₗ[k] W →ₗ[k] U) (x : V) (y : W) (φ : Dual k U) :
    let b := Module.finBasis k V
    φ (f x y) = ∑ i, b.coord i x * φ (f (b i) y) := by
  intro b
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Basis.coord_apply]

/-- The differential of an equivariant bilinear map. -/
theorem action_bilinear (f : V →ₗ[k] W →ₗ[k] U)
    (h : ∀ (g : G) x y, τ g (f x y) = f (ρ g x) (σ g y)) (x : V) (y : W) :
    action τ t l (f x y) = f (action ρ t l x) y + f x (action σ t l y) := by
  let b := Module.finBasis k V
  apply Module.eval_apply_injective k
  ext φ
  change φ (action τ t l (f x y)) = φ (_ + _)
  have eq : coeff τ (f x y) φ =
      ∑ i, coeff ρ x (b.coord i) * coeff σ y (φ.comp (f (b i))) := by
    ext g
    rw [coeff_apply, h, expand f (ρ g x) (σ g y) φ]
    simp only [Finset.sum_apply, Pi.mul_apply, coeff_apply, LinearMap.comp_apply, b]
  rw [action_apply, eq, map_sum, map_add, expand f (action ρ t l x) y φ,
    expand f x (action σ t l y) φ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [t.atOne_mul l (representative_coeff _ _ _) (representative_coeff _ _ _),
    ← action_apply, ← action_apply]
  simp only [coeff_apply, map_one, End.one_apply, LinearMap.comp_apply, b]
  rw [add_comm, mul_comm]

/-- Differentiating a tensor product gives the usual Lie algebra action. -/
theorem action_tmul (x : V) (y : W) :
    action (ρ.tprod σ) t l (x ⊗ₜ[k] y) =
      (action ρ t l x) ⊗ₜ[k] y + x ⊗ₜ[k] (action σ t l y) :=
  action_bilinear ρ σ (ρ.tprod σ) t l (TensorProduct.mk k V W)
    (fun _ _ _ => rfl) x y

/-- Differentiating conjugation gives the commutator. -/
theorem action_linHom (p : V →ₗ[k] W) (x : V) :
    (action (ρ.linHom σ) t l p) x = action σ t l (p x) - p (action ρ t l x) := by
  apply eq_sub_of_add_eq
  symm
  exact action_bilinear (ρ.linHom σ) ρ σ t l (LinearMap.id : (V →ₗ[k] W) →ₗ[k] V →ₗ[k] W)
    (fun g f v => by
      change σ g (f v) = σ g (f (ρ g⁻¹ (ρ g v)))
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]) p x

end CatLib.RepresentationTheory.FunctionTangent
