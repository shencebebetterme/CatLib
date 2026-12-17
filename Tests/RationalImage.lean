/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:36:45 +08:00
-/
import CatLib.AlgebraicGeometry.RationalImage

/-! # Rational fibers and nonempty open sets, with an arbitrary affine base -/

open CatLib.Affine

variable {k A B : Type*} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k B]

example (f : A →ₐ[k] B) (x : A →ₐ[k] k) :
    (⟨RingHom.ker x, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap f.toRingHom) ↔ ∃ y : B →ₐ[k] k, y.comp f = x := by
  refine ⟨exists_lift_of_mem_range_comap f x, ?_⟩
  rintro ⟨y, rfl⟩
  exact ⟨⟨RingHom.ker y, RingHom.ker_isPrime _⟩, rfl⟩

example (U : Set (PrimeSpectrum B)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y : B →ₐ[k] k, (⟨RingHom.ker y, RingHom.ker_isPrime _⟩ : PrimeSpectrum B) ∈ U :=
  exists_point_of_nonempty_open k U ho hne

#print axioms CatLib.Affine.point_eq_of_ker_le
#print axioms CatLib.Affine.exists_point_of_isMaximal
#print axioms CatLib.Affine.exists_point_of_nonempty_locallyClosed
#print axioms CatLib.Affine.exists_point_of_nonempty_open
#print axioms CatLib.Affine.exists_lift_of_mem_range_comap
