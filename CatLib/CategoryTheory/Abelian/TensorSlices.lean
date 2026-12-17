/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:30:25 +08:00
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Detecting tensor subspaces by slices

A tensor belongs to the tensor product of two subspaces if each contraction
in either factor belongs to the opposite subspace. The proof uses dual
coordinates to reconstruct the tensor, then arbitrary splittings of the two
inclusions. Used for the exterior Hom formula for Drinfeld centers.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorSlices
open TensorProduct Module

variable {k A B A' B' : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup A'] [Module k A'] [AddCommGroup B'] [Module k B']

/-- Contract the second factor, leaving the first. -/
def left (φ : B →ₗ[k] k) : A ⊗[k] B →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap.comp (map LinearMap.id φ)

/-- Contract the first factor, leaving the second. -/
def right (φ : A →ₗ[k] k) : A ⊗[k] B →ₗ[k] B :=
  (TensorProduct.lid k B).toLinearMap.comp (map φ LinearMap.id)

@[simp] theorem left_tmul (φ : B →ₗ[k] k) (a : A) (b : B) :
    left φ (a ⊗ₜ[k] b) = φ b • a := rfl

@[simp] theorem right_tmul (φ : A →ₗ[k] k) (a : A) (b : B) :
    right φ (a ⊗ₜ[k] b) = φ a • b := rfl

theorem left_map (f : A →ₗ[k] A') (g : B →ₗ[k] B') (φ : B' →ₗ[k] k)
    (t : A ⊗[k] B) : left φ (map f g t) = f (left (φ.comp g) t) := by
  induction t with
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

theorem right_map (f : A →ₗ[k] A') (g : B →ₗ[k] B') (φ : A' →ₗ[k] k)
    (t : A ⊗[k] B) : right φ (map f g t) = g (right (φ.comp f) t) := by
  induction t with
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

theorem left_ext [FiniteDimensional k B] {s t : A ⊗[k] B}
    (h : ∀ φ : B →ₗ[k] k, left φ s = left φ t) : s = t := by
  let b := finBasis k B
  have e (x : A ⊗[k] B) : ∑ i, left (b.coord i) x ⊗ₜ[k] b i = x := by
    induction x with
    | tmul a y =>
      simp only [left_tmul, Basis.coord_apply, smul_tmul, ← tmul_sum, b.sum_repr]
    | add s t hs ht => simp only [map_add, add_tmul, Finset.sum_add_distrib, hs, ht]
  exact (e s).symm.trans ((Finset.sum_congr rfl fun i _ ↦
    congrArg (· ⊗ₜ[k] b i) (h (b.coord i))).trans (e t))

theorem right_ext [FiniteDimensional k A] {s t : A ⊗[k] B}
    (h : ∀ φ : A →ₗ[k] k, right φ s = right φ t) : s = t := by
  have e (x : A ⊗[k] B) (φ : A →ₗ[k] k) : left φ (TensorProduct.comm k A B x) = right φ x := by
    induction x with
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  apply (TensorProduct.comm k A B).injective
  exact left_ext fun φ ↦ by rw [e, e, h]

/-- A simultaneous criterion for membership in the two tensor factors. -/
theorem exists_preimage [FiniteDimensional k A] [FiniteDimensional k B]
    (f : A' →ₗ[k] A) (g : B' →ₗ[k] B) (hf : Function.Injective f)
    (hg : Function.Injective g) (t : A ⊗[k] B)
    (hl : ∀ φ : B →ₗ[k] k, left φ t ∈ LinearMap.range f)
    (hr : ∀ φ : A →ₗ[k] k, right φ t ∈ LinearMap.range g) :
    ∃ y : A' ⊗[k] B', map f g y = t := by
  obtain ⟨u, hu⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨v, hv⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  have h₁ : map (f.comp u) LinearMap.id t = t := by
    apply left_ext
    intro φ
    obtain ⟨x, hx⟩ := hl φ
    rw [left_map, LinearMap.comp_id, ← hx, LinearMap.comp_apply]
    exact congrArg f (DFunLike.congr_fun hu x)
  have h₂ : map LinearMap.id (g.comp v) t = t := by
    apply right_ext
    intro φ
    obtain ⟨x, hx⟩ := hr φ
    rw [right_map, LinearMap.comp_id, ← hx, LinearMap.comp_apply]
    exact congrArg g (DFunLike.congr_fun hv x)
  refine ⟨map u v t, ?_⟩
  have e := congrArg (map (f.comp u) (LinearMap.id : B →ₗ[k] B)) h₂
  rw [h₁, map_map, LinearMap.id_comp, LinearMap.comp_id] at e
  rw [map_map, e]

end CatLib.TensorSlices
