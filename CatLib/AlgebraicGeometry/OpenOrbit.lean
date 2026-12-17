/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:36:16 +08:00
-/
module

public import CatLib.AlgebraicGeometry.RigidOrbits
public import CatLib.AlgebraicGeometry.GenericInterior
public import CatLib.AlgebraicGeometry.RationalImage

/-!
# Ambient openness of a single rigid orbit

The orbit map of a rigid point is dominant on an irreducible component.
Chevalley's theorem gives a nonempty open in its image on spectra, and
the Nullstellensatz supplies rational lifts. Translating by the action
covers the orbit by opens even if the other orbits have no rigidity
assumption.

Compare Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
namespace CatLib.Affine

variable {X : Type*} {G : Type*} [Group G] [MulAction G X]

/-- For a group acting by continuous maps an orbit with nonempty interior is open. -/
theorem isOpen_orbit_of_interior [TopologicalSpace X] (x : X)
    (hc : ∀ g : G, Continuous (fun z : X => g • z))
    (h : (interior (MulAction.orbit G x)).Nonempty) :
    IsOpen (MulAction.orbit G x) := by
  obtain ⟨z, hz⟩ := h
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨g, hg⟩ : ∃ g : G, g • y = z :=
    (MulAction.orbitRel G X).trans (interior_subset hz) ((MulAction.orbitRel G X).symm hy)
  refine ⟨(fun p : X => g • p) ⁻¹' interior (MulAction.orbit G x), ?_,
    isOpen_interior.preimage (hc g), show g • y ∈ _ from hg.symm ▸ hz⟩
  intro p hp
  exact (MulAction.orbitRel G X).trans
    ((MulAction.orbitRel G X).symm (show g • p ∈ MulAction.orbit G p from ⟨g, rfl⟩))
    (interior_subset hp)

namespace OrbitChart

variable {k A B : Type*} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [IsDomain B]

/-- One rigid point suffices for its class to have nonempty interior in the
entire parameter space. No hypothesis on neighboring classes is needed. -/
theorem interior_class_nonempty {r : Setoid X} (P : OrbitChart k A B r) {x : X}
    (h : P.RigidAt x) :
    (letI := pointTopology P.point
     (interior {y | r y x}).Nonempty) := by
  let := pointTopology P.point
  let := Algebra.FiniteType.isNoetherianRing k A
  let f := P.orbitMap x
  let U := interior (Set.range (PrimeSpectrum.comap f.toRingHom))
  have hg : (⟨RingHom.ker f, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈ U :=
    ker_mem_interior_range_comap f (P.minimalPrime h)
  let V := PrimeSpectrum.comap f.toRingHom ⁻¹' U
  have hV : IsOpen V := isOpen_interior.preimage (PrimeSpectrum.continuous_comap _)
  have hv : V.Nonempty := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    change PrimeSpectrum.comap f.toRingHom ⟨⊥, _⟩ ∈ U
    exact hg
  obtain ⟨p, hp⟩ := exists_point_of_nonempty_open k V hV hv
  let π : X → PrimeSpectrum A := fun y => ⟨RingHom.ker (P.point y), RingHom.ker_isPrime _⟩
  have hc : Continuous π := continuous_induced_dom
  have hs : π ⁻¹' U ⊆ {y | r y x} := by
    intro y hy
    obtain ⟨q, hq⟩ := exists_lift_of_mem_range_comap f (P.point y) (interior_subset hy)
    have mem : P.point y ∈ P.point '' {z | r z x} := by
      rw [← P.image]
      exact ⟨q, hq⟩
    obtain ⟨z, hz, e⟩ := mem
    exact P.injective e ▸ hz
  have mem : p.comp f ∈ P.point '' {y | r y x} := by
    rw [← P.image]
    exact ⟨p, rfl⟩
  obtain ⟨y, _, e⟩ := mem
  refine ⟨y, interior_maximal hs (isOpen_interior.preimage hc) ?_⟩
  change (⟨RingHom.ker (P.point y), RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈ U
  rw [e]
  exact hp

/-- The gauge orbit of a rigid point is Zariski open in the ambient
variety as soon as each fixed gauge acts continuously. -/
theorem isOpen_orbit (P : OrbitChart k A B (MulAction.orbitRel G X)) {x : X}
    (h : P.RigidAt x)
    (hc : ∀ g : G, @Continuous _ _ (pointTopology P.point) (pointTopology P.point)
      (fun y : X => g • y)) :
    @IsOpen _ (pointTopology P.point) (MulAction.orbit G x) := by
  let := pointTopology P.point
  exact isOpen_orbit_of_interior x hc (P.interior_class_nonempty h)

end OrbitChart
end CatLib.Affine
