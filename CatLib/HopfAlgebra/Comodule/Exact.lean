/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Kernels and cokernels of maps of finite-dimensional comodules; exactness and dimension.
-/
public import CatLib.HopfAlgebra.Comodule.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
/-! # Kernels and cokernels of comodule maps -/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

section LinearAlgebra

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (P : Type*) [AddCommMonoid P] [Module k P]

/-- Over a field, tensoring an injective linear map with a module gives an injective map. -/
theorem rTensor_injective {i : V →ₗ[k] W} (hi : Function.Injective i) :
    Function.Injective (i.rTensor P) := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  refine Function.LeftInverse.injective (g := r.rTensor P) fun x => ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id,
    LinearMap.id_apply]

/-- Over a field, the kernel of `f ⊗ id` is the image of `ker f ⊗ P`. -/
theorem mem_range_rTensor_subtype_ker (f : V →ₗ[k] W) {w : V ⊗[k] P}
    (hw : f.rTensor P w = 0) : w ∈ LinearMap.range ((LinearMap.ker f).subtype.rTensor P) := by
  obtain ⟨p, hp⟩ := (LinearMap.ker f).subtype.exists_leftInverse_of_injective
    (LinearMap.ker f).ker_subtype
  have hinj : LinearMap.ker (f.prod p) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    have h1 : f m = 0 := congrArg Prod.fst hm
    have h2 : p m = 0 := congrArg Prod.snd hm
    have h3 : p ((LinearMap.ker f).subtype ⟨m, h1⟩) = ⟨m, h1⟩ := LinearMap.congr_fun hp ⟨m, h1⟩
    have h4 : (⟨m, h1⟩ : LinearMap.ker f) = 0 := h3.symm.trans h2
    exact congrArg Subtype.val h4
  obtain ⟨h, hh⟩ := (f.prod p).exists_leftInverse_of_injective hinj
  have hsum : (h ∘ₗ LinearMap.inl k W (LinearMap.ker f)) ∘ₗ f +
      (LinearMap.ker f).subtype ∘ₗ p = LinearMap.id := by
    ext m
    have h1 : h (f m, p m) = m := LinearMap.congr_fun hh m
    have h2 : h (0, p m) = (p m : V) := by
      have h3 : h (f (p m : V), p ((LinearMap.ker f).subtype (p m))) = (p m : V) :=
        LinearMap.congr_fun hh (p m : V)
      have h4 : p ((LinearMap.ker f).subtype (p m)) = p m := LinearMap.congr_fun hp (p m)
      have h5 : f (p m : V) = 0 := (p m).2
      rw [h4, h5] at h3
      exact h3
    have h6 : ((f m, p m) : W × LinearMap.ker f) = (f m, 0) + (0, p m) := by simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      Submodule.subtype_apply, LinearMap.id_apply]
    rw [← h2, ← map_add, ← h6, h1]
  have hw2 : w = (h ∘ₗ LinearMap.inl k W (LinearMap.ker f)).rTensor P (f.rTensor P w) +
      (LinearMap.ker f).subtype.rTensor P (p.rTensor P w) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, ← LinearMap.add_apply, ← LinearMap.rTensor_add, hsum,
      LinearMap.rTensor_id, LinearMap.id_apply]
  rw [hw, map_zero, zero_add] at hw2
  exact ⟨p.rTensor P w, hw2.symm⟩

/-- Tensoring with a map on the left and with a map on the right commute. -/
theorem rTensor_lTensor_apply {Q : Type*} [AddCommMonoid Q] [Module k Q] (f : V →ₗ[k] W)
    (g : P →ₗ[k] Q) (x : V ⊗[k] P) :
    f.rTensor Q (g.lTensor V x) = g.lTensor W (f.rTensor P x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

end LinearAlgebra

section Intertwine

variable {P : Type u} [AddCommGroup P] [Module k P] (δ : P →ₗ[k] P ⊗[k] A)

end Intertwine

section SubQuotient

variable (M : FDComod k A) {Y : Type u} [AddCommGroup Y] [Module k Y] [Module.Finite k Y]

end SubQuotient

section Kernel

variable {M N : FDComod k A} (f : M ⟶ N)

end Kernel

section Cokernel

variable {M N : FDComod k A} (f : M ⟶ N)

end Cokernel

section MonoEpi

variable {M N : FDComod k A}

/-- An injective map of comodules is a monomorphism. -/
theorem mono_of_injective {f : M ⟶ N} (h : Function.Injective (Hom.toLinearMap f)) : Mono f :=
  ⟨fun _ _ hg => hom_ext (LinearMap.ext fun v =>
    h (LinearMap.congr_fun (congrArg Hom.toLinearMap hg) v))⟩

/-- A surjective map of comodules is an epimorphism. -/
theorem epi_of_surjective {f : M ⟶ N} (h : Function.Surjective (Hom.toLinearMap f)) : Epi f :=
  ⟨fun _ _ hg => hom_ext ((LinearMap.cancel_right h).1 (congrArg Hom.toLinearMap hg))⟩

/-- A bijective map of comodules is an isomorphism: its inverse commutes with the
coactions. -/
noncomputable def isoOfBijective (f : M ⟶ N) (h : Function.Bijective (Hom.toLinearMap f)) :
    M ≅ N where
  hom := f
  inv := ofHom (LinearEquiv.ofBijective (Hom.toLinearMap f) h).symm.toLinearMap (by
    have he : (LinearEquiv.ofBijective (Hom.toLinearMap f) h).symm.toLinearMap ∘ₗ
        Hom.toLinearMap f = LinearMap.id :=
      LinearMap.ext fun v => (LinearEquiv.ofBijective (Hom.toLinearMap f) h).symm_apply_apply v
    refine (LinearMap.cancel_right h.2).1 ?_
    rw [LinearMap.comp_assoc, he, LinearMap.comp_id, LinearMap.comp_assoc, Hom.comm f,
      ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, he, LinearMap.rTensor_id,
      LinearMap.id_comp])
  hom_inv_id := hom_ext (LinearMap.ext fun v =>
    (LinearEquiv.ofBijective (Hom.toLinearMap f) h).symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun v =>
    (LinearEquiv.ofBijective (Hom.toLinearMap f) h).apply_symm_apply v)

end MonoEpi

section Limits

variable {M N : FDComod k A} (f : M ⟶ N)

end Limits

section ShortExact

end ShortExact

end FDComod
