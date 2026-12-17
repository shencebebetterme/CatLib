/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:58:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpanningLattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Restricting an integral monodromy model to a spanning abelian group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open NumberField Constituent TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- An integral local system in the sense of Esnault–Groechenig [7].
The scalar extension isomorphism intertwines the actions on generators. -/
def IntegralModel (ρ : Representation ℂ G V) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra K ℂ)
    (_ : Algebra (𝓞 K) ℂ) (_ : IsScalarTower (𝓞 K) K ℂ)
    (M : Type) (_ : AddCommGroup M) (_ : Module (𝓞 K) M)
    (_ : Module.Finite (𝓞 K) M) (_ : Module.Projective (𝓞 K) M)
    (σ : Representation (𝓞 K) G M) (e : ℂ ⊗[𝓞 K] M ≃ₗ[ℂ] V),
    ∀ g c x, ρ g (e (c ⊗ₜ[𝓞 K] x)) = e (c ⊗ₜ[𝓞 K] σ g x)

theorem IntegralModel.stableSpan {ρ : Representation ℂ G V} (h : IntegralModel ρ) :
    StableSpan ρ := by
  obtain ⟨K,field,nf,alg,alg',tower,M,add,mul,fg,proj,σ,e,act⟩ := h
  let : Module.Finite ℤ M := Module.Finite.trans (𝓞 K) M
  let f : M →ₗ[ℤ] V :=
    (e.toLinearMap.restrictScalars ℤ).comp
      ((TensorProduct.mk (𝓞 K) ℂ M 1).restrictScalars ℤ)
  refine ⟨f.range,Submodule.fg_range f,top_unique ?_,?_⟩
  · intro v hv
    clear hv
    obtain ⟨t,rfl⟩ := e.surjective v
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul c x =>
      have eq : e (c ⊗ₜ[𝓞 K] x) = c • f x := by
        change e _ = c • e (1 ⊗ₜ[𝓞 K] x)
        rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x,rfl⟩)
  · rintro g _ ⟨x,rfl⟩
    exact ⟨σ g x,(act g 1 x).symm⟩

end CatLib.Frobenius.External
