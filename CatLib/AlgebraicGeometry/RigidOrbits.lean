module

public import CatLib.AlgebraicGeometry.CommonPoint
public import CatLib.AlgebraicGeometry.TangentLifts
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Finiteness and openness of rigid orbits

Suppose an equivalence relation on `X` is parametrized by maps `Spec B → Spec A`
from an integral affine variety. At each point require every tangent direction to
lift to a vector field preserving the ideal of the parametrized image. In characteristic
zero each kernel is then a minimal prime. Equal kernels give intersecting orbits by
the weak Nullstellensatz. Thus the quotient is finite and all classes are clopen in
the Zariski topology on `X`.

The locus `X` need not exhaust the ambient scheme. In particular the proof only
requires infinitesimal information at the structures under classification.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7, for the open orbit
argument for associators and monoidal structures.
-/

@[expose] public section

namespace CatLib.Affine

variable {k A B X : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The Zariski topology pulled back along `x ↦ ker (point x)`. -/
@[instance_reducible] def pointTopology (point : X → A →ₐ[k] k) : TopologicalSpace X :=
  TopologicalSpace.induced (fun x => (⟨RingHom.ker (point x), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum A)) inferInstance

/-- The points of `Spec B` parametrize the entire class of each `x`, with coordinates
given by the algebra map `orbitMap x : A →ₐ[k] B`. -/
structure OrbitChart (k A B : Type*) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (r : Setoid X) where
  point : X → A →ₐ[k] k
  injective : Function.Injective point
  orbitMap : X → A →ₐ[k] B
  image : ∀ x, Set.range (fun p : B →ₐ[k] k => p.comp (orbitMap x)) =
    point '' {y | r y x}

namespace OrbitChart

variable {r : Setoid X} (P : OrbitChart k A B r)

/-- The infinitesimal spanning condition for the orbit through `x`. -/
def RigidAt (x : X) : Prop :=
  HasTangentLifts (P.point x) (RingHom.ker (P.orbitMap x))

/-- Functions in the kernel of the parametrization vanish at all points of the orbit. -/
theorem ker_le {x y : X} (hy : r y x) :
    RingHom.ker (P.orbitMap x) ≤ RingHom.ker (P.point y) := by
  have h : P.point y ∈ P.point '' {z | r z x} := ⟨y, hy, rfl⟩
  rw [← P.image] at h
  obtain ⟨p, hp⟩ := h
  intro a ha
  rw [← hp, RingHom.mem_ker, AlgHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]

variable [IsDomain B] [IsNoetherianRing A] [CharZero k]

/-- A rigid orbit fills an irreducible component densely. -/
theorem minimalPrime {x : X} (h : P.RigidAt x) :
    IsMinimalPrime (RingHom.ker (P.orbitMap x)) := by
  have hle := P.ker_le (r.refl x)
  exact (IsMinimalPrime.iff_minimal _).mpr ⟨RingHom.ker_isPrime _, fun _ hq hqx =>
    HasTangentLifts.le_prime h hle hq (hqx.trans hle)⟩

variable [IsAlgClosed k] [Algebra.FiniteType k B]

omit [IsNoetherianRing A] [CharZero k] in
/-- Two orbits with equal vanishing ideals meet, hence coincide. -/
theorem rel_of_ker_eq {x y : X}
    (h : RingHom.ker (P.orbitMap x) = RingHom.ker (P.orbitMap y)) : r y x := by
  obtain ⟨u, v, e⟩ := common_point_of_ker_eq _ _ h
  have hu : u.comp (P.orbitMap x) ∈ P.point '' {z | r z x} := by
    rw [← P.image]; exact ⟨u, rfl⟩
  have hv : u.comp (P.orbitMap x) ∈ P.point '' {z | r z y} := by
    rw [← P.image]; exact ⟨v, e.symm⟩
  obtain ⟨a, ha, ea⟩ := hu
  obtain ⟨b, hb, eb⟩ := hv
  obtain rfl := P.injective (ea.trans eb.symm)
  exact r.trans (r.symm hb) ha

/-- On the rigid locus the equations of the closure detect the orbit itself. -/
theorem rel_iff_ker_le {x y : X} (hx : P.RigidAt x) (hy : P.RigidAt y) :
    r y x ↔ RingHom.ker (P.orbitMap x) ≤ RingHom.ker (P.point y) := by
  refine ⟨P.ker_le, fun he => P.rel_of_ker_eq ?_⟩
  have hyx := HasTangentLifts.le_prime hy (P.ker_le (r.refl y)) (RingHom.ker_isPrime _) he
  exact le_antisymm (((IsMinimalPrime.iff_minimal _).mp (P.minimalPrime hx)).2
    (RingHom.ker_isPrime _) hyx) hyx

/-- Every class determines a distinct minimal prime of `A`, so `X / r` is finite. -/
theorem finite_quotient (h : ∀ x, P.RigidAt x) : Finite (Quotient r) := by
  let f : Quotient r → minimalPrimes A :=
    fun z => ⟨RingHom.ker (P.orbitMap z.out), P.minimalPrime (h z.out)⟩
  have := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  refine Finite.of_injective f fun a b e => ?_
  exact a.out_eq.symm.trans ((Quotient.sound (P.rel_of_ker_eq
    (congrArg Subtype.val e.symm))).trans b.out_eq)

/-- Each class is the zero set of the kernel of its orbit map. -/
theorem isClosed_class (h : ∀ x, P.RigidAt x) (x : X) :
    @IsClosed X (pointTopology P.point) {y | r y x} := by
  let π : X → PrimeSpectrum A := fun y => ⟨RingHom.ker (P.point y), RingHom.ker_isPrime _⟩
  let := pointTopology P.point
  have hc : Continuous π := continuous_induced_dom
  have he : {y | r y x} = π ⁻¹' PrimeSpectrum.zeroLocus (RingHom.ker (P.orbitMap x) : Set A) :=
    Set.ext fun y => P.rel_iff_ker_le (h x) (h y)
  rw [he]
  exact (PrimeSpectrum.isClosed_zeroLocus _).preimage hc

/-- If all orbit tangent spaces fill the ambient tangent spaces, the classes are open. -/
theorem isOpen_class (h : ∀ x, P.RigidAt x) (x : X) :
    @IsOpen X (pointTopology P.point) {y | r y x} := by
  let := pointTopology P.point
  have := P.finite_quotient h
  have he : {y | r y x}ᶜ = ⋃ z ∈ {z : Quotient r | z ≠ Quotient.mk r x},
      {y | r y z.out} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hy => ⟨Quotient.mk r y, fun e => hy (Quotient.exact e),
      Quotient.exact (Quotient.out_eq _).symm⟩, ?_⟩
    rintro ⟨z, hz, hy⟩ hyx
    exact hz (z.out_eq.symm.trans (Quotient.sound (r.trans (r.symm hy) hyx)))
  rw [← isClosed_compl_iff, he]
  exact (Set.toFinite _).isClosed_biUnion fun z _ => P.isClosed_class h z.out

end OrbitChart

end CatLib.Affine
