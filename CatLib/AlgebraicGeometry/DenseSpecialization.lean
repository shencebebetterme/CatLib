/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:14:38 +08:00
-/
module

public import CatLib.AlgebraicGeometry.RationalImage
public import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.FiniteStability

/-! # Dense classes and specialization of finitely many witnesses

Suppose the rational points of an integral affine variety are partitioned
into finitely many classes. At least one class detects every function.
Consequently a finite system of algebraic identities admitting witnesses at
each point of such a class also admits witnesses over any algebraically
closed field containing the coordinate ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open scoped TensorProduct

variable (K : Type*) [Field K] [IsAlgClosed K] (S : Type*) [CommRing S] [IsDomain S]
  [Algebra K S] [Algebra.FiniteType K S]

/-- A nonzero function is detected by some rational point. -/
theorem exists_point_ne_zero {a : S} (ha : a ≠ 0) :
    ∃ x : S →ₐ[K] K, x a ≠ 0 := by
  have h : ((PrimeSpectrum.basicOpen a : Set (PrimeSpectrum S))).Nonempty :=
    ⟨⟨⊥, inferInstance⟩, ha⟩
  obtain ⟨x,hx⟩ := exists_point_of_nonempty_open K _ (PrimeSpectrum.basicOpen a).isOpen h
  exact ⟨x,hx⟩

/-- In a finite covering, one class of rational points is dense.
The classes need not be constructible. -/
theorem exists_dense_family {J : Type*} [Finite J] (P : J → (S →ₐ[K] K) → Prop)
    (cover : ∀ x, ∃ j, P j x) :
    ∃ j, ∀ a : S, (∀ x, P j x → x a = 0) → a = 0 := by
  classical
  let := Fintype.ofFinite J
  by_contra! bad
  choose f hf hn using bad
  obtain ⟨x, hx⟩ := exists_point_ne_zero K S (a := ∏ j, f j)
    (Finset.prod_ne_zero_iff.mpr fun j _ => hn j)
  obtain ⟨j,hj⟩ := cover x
  apply hx
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hf j x hj)

section Generic
variable {R T k : Type*} [CommRing R] [CommRing T] [Field k] [Algebra R k]
    [Algebra R T] [Algebra.FiniteType R T] [IsAlgClosed k]

/-- A finite type algebra with injective structure map admits a point
over an algebraically closed extension of the fraction field. -/
theorem exists_generic_point (hk : Function.Injective (algebraMap R k))
    (ht : Function.Injective (algebraMap R T)) : Nonempty (T →ₐ[R] k) := by
  have := hk.isDomain _
  let F := FractionRing R
  let f : F →ₐ[R] k := IsFractionRing.liftAlgHom (g := Algebra.ofId R k) hk
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R F k := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have : Module.Flat R F := IsLocalization.flat F (nonZeroDivisors R)
  have : Module.Flat R k := Module.Flat.trans R F k
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left R k T ht
  obtain ⟨p⟩ := exists_point k (k ⊗[R] T)
  exact ⟨(p.restrictScalars R).comp Algebra.TensorProduct.includeRight⟩

end Generic
end CatLib.Affine
