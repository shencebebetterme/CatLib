/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:51:25 +08:00
-/
module

public import CatLib.RepresentationTheory.FunctionTangent

/-! # Infinitesimal actions on finite-dimensional representations

On a matrix coefficient the translate tensor is a finite sum indexed by
a basis. Conversely, inserting the inverse matrix in the first argument
recovers the derivative of the original coefficient from its translate.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepresentationTheory.FunctionTangent
open Module TensorProduct
open scoped TensorProduct

variable {k G K V : Type*} [Field k] [Group G] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- Matrix coefficients, as a bilinear map. -/
def coeff : V →ₗ[k] Dual k V →ₗ[k] (G → k) :=
  { toFun := fun x => LinearMap.pi fun g => Dual.eval k V (ρ g x)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

@[simp] theorem coeff_apply (x : V) (φ : Dual k V) (g : G) :
    coeff ρ x φ g = φ (ρ g x) := rfl

variable [FiniteDimensional k V]

omit [FiniteDimensional k V] in
private theorem expansion {ι : Type*} [Fintype ι] (b : Basis ι k V)
    (φ : Dual k V) (g : G) (v : V) :
    ∑ i, φ (ρ g (b i)) * b.coord i v = φ (ρ g v) := by
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, mul_comm]

theorem representative_coeff (x : V) (φ : Dual k V) : Representative (coeff ρ x φ) := by
  let b := Module.finBasis k V
  let z := ∑ i, (fun g => φ (ρ g⁻¹ (b i))) ⊗ₜ[k] coeff ρ x (b.coord i)
  have hz (g h : G) : kernelMap z g h = coeff ρ x φ (g⁻¹ * h) := by
    simp only [z, map_sum, Finset.sum_apply, kernelMap_tmul, coeff_apply, map_mul,
      Module.End.mul_apply]
    exact expansion ρ b φ _ _
  intro g h
  rw [translate_eq hz, hz]

variable (t : FunctionTangent k G K)

/-- An infinitesimal operator on V, with coefficients projected back to k. -/
def action (l : K →ₗ[k] k) : Module.End k V :=
  (Module.evalEquiv k V).symm.toLinearMap.comp
    ((LinearMap.llcomp k (Dual k V) (G → k) k (t.atOne l)).comp (coeff ρ))

@[simp] theorem action_apply (l : K →ₗ[k] k) (x : V) (φ : Dual k V) :
    φ (action ρ t l x) = t.atOne l (coeff ρ x φ) :=
  Module.apply_evalEquiv_symm_apply k V φ ((t.atOne l).comp (coeff ρ x))

/-- Any invariant subspace for the group is invariant under all infinitesimal operators. -/
theorem action_mem (S : Submodule k V) (stable : ∀ g, ∀ x ∈ S, ρ g x ∈ S)
    (l : K →ₗ[k] k) (x : V) (hx : x ∈ S) : action ρ t l x ∈ S := by
  by_contra hn
  obtain ⟨φ,ne,le⟩ := Submodule.exists_le_ker_of_notMem hn
  have z : coeff ρ x φ = 0 := funext fun g => le (stable g x hx)
  exact ne (by rw [action_apply, z, map_zero])

private theorem insert_inverse (x : V) (φ : Dual k V) :
    let b := Module.finBasis k V
    (1 : G → k) ⊗ₜ[k] coeff ρ x φ =
      ∑ i, (coeff ρ (b i) φ ⊗ₜ[k] (1 : G → k)) * translate (coeff ρ x (b.coord i)) := by
  intro b
  apply kernelMap_injective
  ext g h
  simp only [map_sum, Finset.sum_apply, kernelMap_mul, Pi.mul_apply, kernelMap_tmul,
    Pi.one_apply, one_mul, mul_one, representative_coeff ρ x _ g h, coeff_apply]
  rw [expansion ρ b φ g (ρ (g⁻¹ * h) x), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- Vanishing of the infinitesimal action forces the derivative of each
matrix coefficient at the original point to vanish. -/
theorem diff_coeff_eq_zero (x : V) (h : ∀ l, action ρ t l x = 0) (φ : Dual k V) :
    t.diff (coeff ρ x φ) = 0 := by
  have zero (ψ : Dual k V) : t.second (translate (coeff ρ x ψ)) = 0 := by
    apply Module.eval_apply_injective k
    ext l
    change t.atOne l (coeff ρ x ψ) = l 0
    rw [map_zero]
    rw [← action_apply, h, map_zero]
  have d1 : t.diff 1 = 0 := by
    have h1 := t.leibniz 1 1
    simp only [one_mul, map_one] at h1
    exact add_left_cancel (h1.symm.trans (add_zero _).symm)
  have eq := congrArg t.second (insert_inverse ρ x φ)
  simpa only [map_sum, second_tmul, map_one, one_mul, second_mul, zero, d1,
    mul_zero, add_zero, Finset.sum_const_zero] using eq

end CatLib.RepresentationTheory.FunctionTangent
