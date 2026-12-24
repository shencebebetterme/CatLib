/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:12:59 +08:00
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Restricting an injective map over an algebraic extension to finitely many copies

Choose a finite subalgebra containing all the coefficients in the images
of a basis. Restricting scalars along this one subalgebra preserves every
intertwining identity over the ground field.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteScalarDescent
open scoped TensorProduct
open TensorProduct Module
set_option backward.isDefEq.respectTransparency false
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]

def incl (S : Subalgebra k K) (M : Type*) [AddCommGroup M] [Module k M] :
    S ⊗[k] M →ₗ[k] K ⊗[k] M := S.val.toLinearMap.rTensor M

theorem inj (S : Subalgebra k K) : Function.Injective (incl S M) :=
  Flat.rTensor_preserves_injective_linearMap (M := M) S.val.toLinearMap Subtype.val_injective

theorem finite_coefficients [Algebra.IsIntegral k K] (s : Set (K ⊗[k] N)) (hs : s.Finite) :
    ∃ S : Subalgebra k K, FiniteDimensional k S ∧ s ⊆ LinearMap.range (incl S N) := by
  obtain ⟨J,⟨t,ht⟩,le⟩ := Submodule.exists_fg_le_subset_range_rTensor_subtype s hs
  let S := Algebra.adjoin k (t : Set K)
  have sub : J ≤ S.toSubmodule := by
    rw [← ht]
    exact Submodule.span_le.mpr Algebra.subset_adjoin
  refine ⟨S,Algebra.finite_adjoin_of_finite_of_isIntegral t.finite_toSet
    (fun x _ => Algebra.IsIntegral.isIntegral x),?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := le hx
  clear hx
  refine ⟨(Submodule.inclusion sub).rTensor N y,?_⟩
  induction y with
  | tmul a v => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

theorem stable (S : Subalgebra k K) (a : S) {x : K ⊗[k] N}
    (hx : x ∈ LinearMap.range (incl S N)) : (a:K) • x ∈ LinearMap.range (incl S N) := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨a • y,?_⟩
  induction y with
  | tmul b z => simp [incl,TensorProduct.smul_tmul']
  | add y z hy hz => simp only [smul_add,map_add,hy,hz]

variable (e : K ⊗[k] M →ₗ[K] K ⊗[k] N)

theorem finite_model [FiniteDimensional k M] [Algebra.IsIntegral k K] :
    ∃ S : Subalgebra k K, FiniteDimensional k S ∧
      ∀ x, e (incl S M x) ∈ LinearMap.range (incl S N) := by
  let b := Module.finBasis k M
  let f := (e.restrictScalars k).comp (TensorProduct.mk k K M 1)
  obtain ⟨S,hS,h⟩ := finite_coefficients (Set.range (f ∘ b)) (Set.finite_range _)
  have one (v : M) : e (1 ⊗ₜ[k] v) ∈ LinearMap.range (incl S N) := by
    have le : Submodule.span k (Set.range b) ≤ (LinearMap.range (incl S N)).comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h ⟨i,rfl⟩
    exact le (by rw [b.span_eq]; trivial : v ∈ Submodule.span k (Set.range b))
  refine ⟨S,hS,fun x => ?_⟩
  induction x with
  | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | tmul a v =>
    have t : incl S M (a ⊗ₜ[k] v) = (a:K) • (1 ⊗ₜ[k] v) := by
      simp [incl,TensorProduct.smul_tmul']
    rw [t,map_smul]
    exact stable S a (one v)

variable (S : Subalgebra k K) [FiniteDimensional k S]

def coords (M : Type*) [AddCommGroup M] [Module k M] :
    S ⊗[k] M ≃ₗ[k] (Fin (finrank k S) → M) :=
  (TensorProduct.comm k S M).trans (((Module.finBasis k S).equivFun.lTensor M).trans
    (TensorProduct.piScalarRight k k M _))

theorem coords_tmul (s : S) (x : M) (i : Fin (finrank k S)) :
    coords S M (s ⊗ₜ[k] x) i = (Module.finBasis k S).equivFun s i • x := rfl

theorem coords_map (f : M →ₗ[k] M) (x : S ⊗[k] M) :
    coords S M (f.lTensor S x) = f ∘ coords S M x := by
  induction x with
  | tmul s x =>
    ext i
    rw [Function.comp_apply,LinearMap.lTensor_tmul,coords_tmul,coords_tmul,map_smul]
  | add x y hx hy =>
    ext i
    simp only [map_add,hx,hy,Pi.add_apply,Function.comp_apply]

def pack (M : Type*) [AddCommGroup M] [Module k M] :
    (Fin (finrank k S) → M) →ₗ[k] K ⊗[k] M :=
  (incl S M).comp (coords S M).symm.toLinearMap

theorem pack_inj : Function.Injective (pack S M) :=
  (inj S).comp (coords S M).symm.injective

theorem pack_map (f : M →ₗ[k] M) (x : Fin (finrank k S) → M) :
    pack S M (f ∘ x) = f.lTensor K (pack S M x) := by
  obtain ⟨y,rfl⟩ := (coords S M).surjective x
  rw [← coords_map]
  simp only [pack,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  induction y with
  | tmul a v => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

/-- An intertwiner over the extension yields one on finite direct powers.
The same power and the same map work for all intertwining identities. -/
theorem copies [Algebra.IsIntegral k K] [FiniteDimensional k M] (he : Function.Injective e) :
    ∃ (d : ℕ) (_ : 0 < d) (u : (Fin d → M) →ₗ[k] (Fin d → N)), Function.Injective u ∧
      ∀ (f : M →ₗ[k] M) (g : N →ₗ[k] N), (∀ x, e (f.lTensor K x) = g.lTensor K (e x)) →
        ∀ x, u (f ∘ x) = g ∘ u x := by
  obtain ⟨T,hT,ht⟩ := finite_model e
  let a := (e.restrictScalars k).comp (pack T M)
  have h (x) : a x ∈ LinearMap.range (pack T N) := by
    obtain ⟨y,hy⟩ := ht ((coords T M).symm x)
    exact ⟨coords T N y,by simpa only [pack,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using (show incl T N y = a x from hy)⟩
  let p := LinearEquiv.ofInjective (pack T N) (pack_inj T)
  let u := p.symm.toLinearMap.comp (a.codRestrict _ h)
  have eq (x) : pack T N (u x) = e (pack T M x) :=
    congrArg Subtype.val (p.apply_symm_apply (a.codRestrict _ h x))
  refine ⟨_,Module.finrank_pos,u,fun x y hxy => pack_inj T (he ?_),fun f g hfg x => ?_⟩
  · rw [← eq,← eq,hxy]
  · apply pack_inj T
    rw [eq,pack_map,hfg,pack_map,eq]

end CatLib.FiniteScalarDescent
