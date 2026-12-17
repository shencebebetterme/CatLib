/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:11:09 +08:00
-/
module

public import CatLib.AlgebraicGeometry.OpenDescent
public import CatLib.AlgebraicGeometry.OpenOrbit

/-!
# Number-field representatives in a parametrized family

A tangent-surjective parametrization from a smooth irreducible variety
has an image containing a nonempty open subset. If the target has
equations over the algebraic numbers, the image therefore contains a
point over a number field. No rationality of the parametrization itself
is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open MvPolynomial

variable {k A B X Y σ : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsDomain B]
    [Algebra.FormallySmooth k B] [Finite σ]

/-- An algebraic parametrization with surjective differential at a single
point attains number-field coordinates, provided the ambient equations
descend to the algebraic closure of the rationals. -/
theorem exists_numberField_of_tangent (point : X → A →ₐ[k] k) (inj : Function.Injective point)
    (coord : X → σ → k)
    (poly : ∀ a : A, ∃ p : MvPolynomial σ k, ∀ x, point x a = eval (coord x) p)
    (recover : ∀ x (z : σ → k), (∀ p : MvPolynomial σ (algebraicClosure ℚ k),
      aeval (coord x) p = 0 → aeval z p = 0) → ∃ y, coord y = z)
    (f : A →ₐ[k] B) (e : B →ₐ[k] k) (ht : TangentSurjective f e)
    (u : Y → X) (image : ∀ q : B →ₐ[k] k, ∃ y, q.comp f = point (u y)) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ y, ∀ i, coord (u y) i ∈ K := by
  let := pointTopology point
  let := Algebra.FiniteType.isNoetherianRing k A
  have hle : RingHom.ker f ≤ RingHom.ker (e.comp f) := by
    intro a ha
    rw [RingHom.mem_ker, AlgHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]
  have hmin : IsMinimalPrime (RingHom.ker f) :=
    (IsMinimalPrime.iff_minimal _).mpr ⟨RingHom.ker_isPrime _, fun _ hq hqx =>
      le_prime_of_le_all_pow (RingHom.ker_ne_top _) ht.ker_le_pow hq (hqx.trans hle)⟩
  let U := interior (Set.range (PrimeSpectrum.comap f.toRingHom))
  let V := PrimeSpectrum.comap f.toRingHom ⁻¹' U
  have hV : IsOpen V := isOpen_interior.preimage (PrimeSpectrum.continuous_comap _)
  have hv : V.Nonempty := ⟨⟨⊥, Ideal.isPrime_bot⟩, ker_mem_interior_range_comap f hmin⟩
  obtain ⟨p, hp⟩ := exists_point_of_nonempty_open k V hV hv
  obtain ⟨a, ha⟩ := image p
  let π : X → PrimeSpectrum A := fun x => ⟨RingHom.ker (point x), RingHom.ker_isPrime _⟩
  have hc : Continuous π := continuous_induced_dom
  have ha' : u a ∈ π ⁻¹' U := by
    change (⟨RingHom.ker (point (u a)), RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈ U
    rw [← ha]
    exact hp
  obtain ⟨K, nf, x, hx, hK⟩ := exists_numberField_coordinates point coord poly
    (isOpen_interior.preimage hc) ha' (recover _)
  obtain ⟨q, hq⟩ := exists_lift_of_mem_range_comap f (point x) (interior_subset hx)
  obtain ⟨b, hb⟩ := image q
  exact ⟨K, nf, b, by rw [inj (hb.symm.trans hq)]; exact hK⟩

end CatLib.Affine
