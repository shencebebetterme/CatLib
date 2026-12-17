/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:03:31 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Scalar extension with a specified field embedding

For a comparison between independent copies of a fiber functor we need
two embeddings into the same field. Keep them explicit, including in
the evaluation of a covector on a vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.FieldExtension

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u

variable {K Ω : Type u} [Field K] [Field Ω] (σ : K →+* Ω)
    (V W : ModuleCat.{u} K)

/-- The image of an original vector in the extended module. -/
def vector (x : V) : (ModuleCat.extendScalars σ).obj V := by
  let := σ.toAlgebra
  exact (1 : Ω) ⊗ₜ[K] x

/-- The covector obtained by extending scalars along `σ`. -/
def form (φ : Dual K V) : Dual Ω ((ModuleCat.extendScalars σ).obj V) := by
  let := σ.toAlgebra
  exact (TensorProduct.isBaseChange K V Ω).toDual φ

@[simp] theorem form_vector (φ : Dual K V) (x : V) :
    form σ V φ (vector σ V x) = σ (φ x) := by
  let := σ.toAlgebra
  exact (TensorProduct.isBaseChange K V Ω).toDual_comp_apply φ x

@[simp] theorem map_vector (f : V ⟶ W) (x : V) :
    (ModuleCat.extendScalars σ).map f (vector σ V x) = vector σ W (f x) := rfl

theorem vector_ext {Z : ModuleCat.{u} Ω} {f g : (ModuleCat.extendScalars σ).obj V ⟶ Z}
    (h : ∀ x, f (vector σ V x) = g (vector σ V x)) : f = g :=
  ModuleCat.ExtendScalars.hom_ext h

theorem form_map (f : V ⟶ W) (φ : Dual K W) :
    (form σ W φ).comp ((ModuleCat.extendScalars σ).map f).hom =
      form σ V (φ.comp f.hom) := by
  let := σ.toAlgebra
  apply (TensorProduct.isBaseChange K V Ω).algHom_ext
  intro x
  change form σ W φ ((ModuleCat.extendScalars σ).map f (vector σ V x)) =
    form σ V (φ.comp f.hom) (vector σ V x)
  rw [map_vector, form_vector, form_vector]
  rfl

variable [FiniteDimensional K V]

theorem form_ext {x y : (ModuleCat.extendScalars σ).obj V}
    (h : ∀ φ, form σ V φ x = form σ V φ y) : x = y := by
  let := σ.toAlgebra
  apply (Module.evalEquiv Ω (Ω ⊗[K] V)).injective
  exact (TensorProduct.isBaseChange K V Ω).dual.algHom_ext _ _ h

/-- Semilinear coordinates on the original dual represent one vector
after scalar extension. -/
theorem exists_vector (h : Dual K V → Ω)
    (hadd : ∀ φ ψ, h (φ + ψ) = h φ + h ψ)
    (hsmul : ∀ (a : K) φ, h (a • φ) = σ a * h φ) :
    ∃ x : (ModuleCat.extendScalars σ).obj V, ∀ φ, form σ V φ x = h φ := by
  let := σ.toAlgebra
  let g : Dual K V →ₗ[K] Ω := ⟨⟨h,hadd⟩,hsmul⟩
  let d := (TensorProduct.isBaseChange K V Ω).dual
  let e := Module.evalEquiv Ω (Ω ⊗[K] V)
  refine ⟨e.symm (d.lift g), fun φ => ?_⟩
  exact (LinearMap.congr_fun (e.apply_symm_apply (d.lift g)) (form σ V φ)).trans
    (d.lift_eq g φ)

end CatLib.Tannaka.FieldExtension
