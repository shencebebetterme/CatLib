/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:04:54 +08:00
-/
module

public import CatLib.AlgebraicGeometry.RationalDensity
public import CatLib.AlgebraicGeometry.RigidOrbits

/-! # Number-field representatives of open classes

The orbit argument in EGNO Corollary 9.1.8 needs only one nonempty
open subset of a class. Equations for the ambient space can be supplied
by a reconstruction procedure on the coordinates. No rationality of the
orbit map or of the chosen starting point is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open MvPolynomial

variable {k A X : Type*} [Field k] [CommRing A] [Algebra k A]
    (point : X → A →ₐ[k] k)

/-- A function which does not vanish at the given point, and whose
nonvanishing locus lies inside a prescribed open neighborhood. -/
theorem exists_principal_neighborhood {U : Set X} (h : @IsOpen X (pointTopology point) U)
    {x : X} (hx : x ∈ U) :
    ∃ a : A, point x a ≠ 0 ∧ ∀ y, point y a ≠ 0 → y ∈ U := by
  obtain ⟨S, hs, rfl⟩ := isOpen_induced_iff.mp h
  obtain ⟨_, ⟨a,rfl⟩, ha, sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hs _ hx
  exact ⟨a, ha, fun _ e => sub e⟩

variable [IsAlgClosed k] [CharZero k] {σ : Type*} [Finite σ]

/-- Move a point to a number field while keeping it inside a given open set. -/
theorem exists_numberField_coordinates (coord : X → σ → k)
    (poly : ∀ a : A, ∃ p : MvPolynomial σ k, ∀ y, point y a = eval (coord y) p)
    {U : Set X} (h : @IsOpen X (pointTopology point) U) {x : X} (hx : x ∈ U)
    (recover : ∀ z : σ → k, (∀ p : MvPolynomial σ (algebraicClosure ℚ k),
      aeval (coord x) p = 0 → aeval z p = 0) → ∃ y, coord y = z) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ y ∈ U, ∀ i, coord y i ∈ K := by
  obtain ⟨a, ha, sub⟩ := exists_principal_neighborhood point h hx
  obtain ⟨p, hp⟩ := poly a
  rw [hp] at ha
  obtain ⟨K, nf, z, nz, he⟩ := exists_numberField_point (coord x) p ha
  obtain ⟨y, ey⟩ := recover _ he
  exact ⟨K, nf, y, sub _ (by rw [hp, ey]; exact nz), fun i => by rw [ey]; exact (z i).property⟩

end CatLib.Affine
