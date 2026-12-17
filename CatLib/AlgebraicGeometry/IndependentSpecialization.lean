/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:12:01 +08:00
-/
module

public import CatLib.AlgebraicGeometry.CommonDensePoint
public import CatLib.AlgebraicGeometry.TensorDomain
public import Mathlib.RingTheory.FiniteStability

/-! # Specialization along independent field embeddings

Let `τ` and `σ` be linearly disjoint copies of an algebraically closed
extension `K/k`. A finite collection of elements can be specialized
to `K`, fixing the `σ` copy and sending prescribed elements in the
`τ` copy to `k`. The finite type hypothesis concerns just the chosen
finite collection, never the extension `K/k`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine

open PrimeSpectrum
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k K A B : Type*} [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
    [Algebra k K] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]

/-- A dominant morphism to the base change of an affine variety has
a rational point mapping to a point over the original field. -/
theorem exists_lift_rational (f : K ⊗[k] A →ₐ[K] B) (hf : Function.Injective f) :
    ∃ (p : A →ₐ[k] k) (q : B →ₐ[K] K),
      ∀ a, q (f ((1 : K) ⊗ₜ[k] a)) = algebraMap k K (p a) := by
  let := tensor_isDomain k K A
  have h : (⊥ : Ideal (K ⊗[k] A)) ∈ minimalPrimes (K ⊗[k] A) := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    exact Set.mem_singleton _
  have hx := interior_of_nil_kernel f
    (fun a e => (hf (e.trans (map_zero f).symm)).symm ▸ IsNilpotent.zero) _ h
  obtain ⟨_,⟨b,rfl⟩,hb,sub⟩ :=
    isTopologicalBasis_basic_opens.isOpen_iff.mp isOpen_interior _ hx
  obtain ⟨a,ha,hn⟩ := specializeRight_ne_zero (x := b) hb
  obtain ⟨p,hp⟩ := exists_point_ne_zero k A ha
  let v := Algebra.TensorProduct.lift (AlgHom.id K K) ((Algebra.ofId k K).comp p)
    (fun _ _ => Commute.all _ _)
  have eq (t : K ⊗[k] A) : v t = specializeRight p t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul x y => rfl
  have nv : v b ≠ 0 := (eq b).symm ▸ hn p hp
  obtain ⟨q,hq⟩ := exists_lift_of_mem_range_comap f v (interior_subset (sub nv))
  refine ⟨p,q,fun a => ?_⟩
  change q.comp f _ = _
  rw [hq]
  change 1 * algebraMap k K (p a) = _
  rw [one_mul]

variable {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- Simultaneously specialize finitely many comparison entries and
the coefficients of a finite diagram. The first copy of `K` is fixed. -/
theorem specialize_independent (σ τ : K →ₐ[k] Ω)
    (inj : Function.Injective (Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)))
    (s : Finset K) (t : Finset Ω) :
    ∃ (D : Subring Ω) (q : D →+* K), (↑t : Set Ω) ⊆ D ∧
      (∀ a : K, ∃ h : σ a ∈ D, q ⟨σ a,h⟩ = a) ∧
      (∀ a ∈ s, ∃ (b : k) (h : τ a ∈ D), q ⟨τ a,h⟩ = algebraMap k K b) := by
  classical
  let := σ.toRingHom.toAlgebra
  let : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun a => (σ.commutes a).symm
  let A := Algebra.adjoin k (↑s : Set K)
  let B := Algebra.adjoin K (↑(t ∪ s.image τ) : Set Ω)
  have : Algebra.FiniteType k A :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  have : Algebra.FiniteType K B :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  have mem (a : A) : τ a ∈ B := by
    have sub : A ≤ (B.restrictScalars k).comap τ := by
      apply Algebra.adjoin_le
      intro x hx
      exact Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem τ hx))
    exact sub a.property
  let i : A →ₐ[k] B := (τ.comp A.val).codRestrict (B.restrictScalars k) mem
  let f := Algebra.TensorProduct.lift (Algebra.ofId K B) i (fun _ _ => Commute.all _ _)
  have hf : Function.Injective f := by
    let j := Algebra.TensorProduct.map (AlgHom.id K K) A.val
    have hj : Function.Injective j :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    let b := Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)
    have e (x : K ⊗[k] A) : b (j x) = B.val (f x) := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
      | tmul x y => rfl
    intro x y h
    exact hj (inj ((e x).trans ((congrArg B.val h).trans (e y).symm)))
  obtain ⟨p,q,h⟩ := exists_lift_rational f hf
  refine ⟨B.toSubring,q.toRingHom,fun _ hx =>
    Algebra.subset_adjoin (Finset.mem_union_left _ hx), fun a => ?_, fun a ha => ?_⟩
  · exact ⟨B.algebraMap_mem a,q.commutes a⟩
  · let a' : A := ⟨a,Algebra.subset_adjoin ha⟩
    refine ⟨p a',mem a',?_⟩
    have e := h a'
    change q (Algebra.ofId K B 1 * i a') = _ at e
    rw [map_one,one_mul] at e
    exact e

end CatLib.Affine
