/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:35:22 +08:00
-/
module

public import CatLib.AlgebraicGeometry.RigidOrbits

/-! # Continuity for maps of affine points

For any two families of points, a homomorphism of coordinate algebras
representing a map of the families induces a continuous map in their
Zariski topologies. The families need not exhaust either affine scheme.
-/

@[expose] public section
namespace CatLib.Affine

variable {k A B X Y : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- A map `f : X → Y` satisfying `q (f x) = (p x) ∘ φ` is continuous for
the topologies pulled back from the corresponding prime spectra. -/
theorem continuous_of_pullback (p : X → A →ₐ[k] k) (q : Y → B →ₐ[k] k)
    (f : X → Y) (φ : B →ₐ[k] A) (h : ∀ x, (p x).comp φ = q (f x)) :
    @Continuous X Y (pointTopology p) (pointTopology q) f := by
  let π : X → PrimeSpectrum A := fun x => ⟨RingHom.ker (p x), RingHom.ker_isPrime _⟩
  let := pointTopology p
  have hc : Continuous π := continuous_induced_dom
  apply continuous_induced_rng.mpr
  refine ((PrimeSpectrum.continuous_comap φ.toRingHom).comp hc).congr ?_
  intro x
  apply PrimeSpectrum.ext_iff.mpr
  change (RingHom.ker (p x)).comap φ.toRingHom = RingHom.ker (q (f x))
  rw [← h]
  exact AlgHom.comap_ker (p x) φ

end CatLib.Affine
