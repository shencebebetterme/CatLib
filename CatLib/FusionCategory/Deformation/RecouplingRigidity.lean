/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:43:28 +08:00
-/
module

public import CatLib.AlgebraicGeometry.RigidOrbits
public import CatLib.FusionCategory.Deformation.AssociatorOrbit
public import CatLib.FusionCategory.Deformation.AssociatorEquivalence

/-!
# From infinitesimal to formal rigidity for the pentagon

The normalized change-of-basis group is a product of general linear groups.
Its orbit map represents the action over every test algebra, so lifting dual
numbers is exactly the assertion that each first-order associator is pure gauge.
Formal smoothness gives rigidity over every complete augmented base, and the
component argument gives finitely many orbits of infinitesimally rigid solutions.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section

namespace CatLib.FusionMultiplicity.Rules

open CatLib.Affine CategoryTheory

variable {I M k R : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  {N : Rules I M} [Field k] [CommRing R] [Algebra k R]

/-- The coordinate map of a recoupling identifies gauge equivalence classes
with the images of the corresponding affine orbit morphisms. -/
def recouplingChart (N : Rules I M) (k : Type) [Field k] :
    OrbitChart k (N.AssociatorAlgebra k) (N.GaugeAlgebra k)
      (MulAction.orbitRel (N.VertexGauge k) (N.Recoupling k)) where
  point A := A.specialize k
  injective := (N.associatorAlgebraEquiv k k).symm.injective
  orbitMap A := A.orbitMap
  image A := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := (N.gaugeAlgebraEquiv k k).symm.surjective q
      exact ⟨g • A, ⟨g, rfl⟩, (A.specialize_comp_orbitMap g).symm⟩
    · rintro ⟨B, ⟨g, rfl⟩, rfl⟩
      exact ⟨gaugeSpecialize k g, A.specialize_comp_orbitMap g⟩

namespace Recoupling

variable (A : N.Recoupling k)

/-- A deformation over `R` with residue `A` is induced by vertex bases
congruent to the identity. -/
def RigidOver (x : R →ₐ[k] k) : Prop :=
  ∀ D : N.Recoupling R, D.map x.toRingHom = A →
    ∃ g : N.VertexGauge R, mapGauge x.toRingHom g = 1 ∧ g • A.map (algebraMap k R) = D

/-- At order one the coefficients lie in `k[ε] / (ε²)`. -/
def InfinitesimallyRigid : Prop := A.RigidOver (residueDual k)

/-- The categorical coefficient condition is the lifting property of the orbit map. -/
theorem rigidOver_iff (x : R →ₐ[k] k) :
    A.RigidOver x ↔ ∀ p : N.AssociatorAlgebra k →ₐ[k] R, x.comp p = A.specialize k →
      ∃ q : N.GaugeAlgebra k →ₐ[k] R, x.comp q = N.gaugeIdentity k ∧ q.comp A.orbitMap = p := by
  have recEq (D : N.Recoupling R) :
      x.comp (D.specialize k) = A.specialize k ↔ D.map x.toRingHom = A := by
    rw [← (N.associatorAlgebraEquiv k k).injective.eq_iff, associatorAlgebraEquiv_comp]
    change ((N.associatorAlgebraEquiv k R) ((N.associatorAlgebraEquiv k R).symm D)).map _ =
      (N.associatorAlgebraEquiv k k) ((N.associatorAlgebraEquiv k k).symm A) ↔ _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have gaugeEq (g : N.VertexGauge R) :
      x.comp (gaugeSpecialize k g) = N.gaugeIdentity k ↔ mapGauge x.toRingHom g = 1 := by
    rw [← (N.gaugeAlgebraEquiv k k).injective.eq_iff]
    change mapGauge x.toRingHom
      ((N.gaugeAlgebraEquiv k R) ((N.gaugeAlgebraEquiv k R).symm g)) =
      (N.gaugeAlgebraEquiv k k) ((N.gaugeAlgebraEquiv k k).symm 1) ↔ _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  constructor
  · intro h p hp
    obtain ⟨D, rfl⟩ := (N.associatorAlgebraEquiv k R).symm.surjective p
    obtain ⟨g, hg, hD⟩ := h D ((recEq D).mp hp)
    refine ⟨gaugeSpecialize k g, (gaugeEq g).mpr hg, ?_⟩
    rw [specialize_comp_orbitMap, hD]
    rfl
  · intro h D hD
    obtain ⟨q, hq, hp⟩ := h (D.specialize k) ((recEq D).mpr hD)
    obtain ⟨g, rfl⟩ := (N.gaugeAlgebraEquiv k R).symm.surjective q
    refine ⟨g, (gaugeEq g).mp hq, (N.associatorAlgebraEquiv k R).symm.injective ?_⟩
    exact (A.specialize_comp_orbitMap g).symm.trans hp

/-- The tangent criterion in the normalized coordinates, with arbitrary multiplicities. -/
theorem infinitesimallyRigid_iff :
    A.InfinitesimallyRigid ↔ TangentSurjective A.orbitMap (N.gaugeIdentity k) := by
  rw [tangentSurjective_iff_liftsDualPoints, InfinitesimallyRigid, rigidOver_iff,
    LiftsDualPoints, gaugeIdentity_comp_orbitMap]

/-- Infinitesimal rigidity gives a gauge over the full complete base `R`. -/
theorem formal_rigidity (h : A.InfinitesimallyRigid) (x : R →ₐ[k] k)
    [IsAdicComplete (RingHom.ker x) R] : A.RigidOver x := by
  have := N.gaugeAlgebra_formallySmooth k
  apply (A.rigidOver_iff x).mpr
  intro p hp
  exact (A.infinitesimallyRigid_iff.mp h).formal_lift x p
    (hp.trans A.gaugeIdentity_comp_orbitMap.symm)

/-- The ideal of the gauge orbit vanishes to every order at a rigid associator. -/
theorem rigidAt (h : A.InfinitesimallyRigid) : (recouplingChart N k).RigidAt A := by
  have := N.gaugeAlgebra_formallySmooth k
  exact (recouplingChart N k).rigidAt_of_tangentSurjective
    A.gaugeIdentity_comp_orbitMap (A.infinitesimallyRigid_iff.mp h)

end Recoupling

variable (N) (k) [IsAlgClosed k]

/-- For any fixed rules, the infinitesimally rigid pentagons have finitely many
gauge classes, even if the scheme also contains nonrigid solutions. -/
theorem finite_rigid_recouplings :
    ∃ T : Finset (N.Recoupling k), (∀ A ∈ T, A.InfinitesimallyRigid) ∧
      ∀ D : N.Recoupling k, D.InfinitesimallyRigid → ∃ A ∈ T, ∃ g : N.VertexGauge k, g • A = D := by
  have := N.gaugeAlgebra_isDomain k
  exact (recouplingChart N k).finite_representatives {A | A.InfinitesimallyRigid}
    fun A h => A.rigidAt h

/-- The quotient of the whole scheme of recouplings is finite if every
point satisfies the first-order criterion. -/
theorem finite_recoupling_orbits (h : ∀ A : N.Recoupling k, A.InfinitesimallyRigid) :
    Finite (MulAction.orbitRel.Quotient (N.VertexGauge k) (N.Recoupling k)) := by
  have := N.gaugeAlgebra_isDomain k
  exact (recouplingChart N k).finite_quotient fun A => A.rigidAt (h A)

/-- Openness in the Zariski topology pulled back from associator coordinates. -/
theorem isOpen_recoupling_orbit (h : ∀ A : N.Recoupling k, A.InfinitesimallyRigid)
    (A : N.Recoupling k) :
    @IsOpen _ (pointTopology (recouplingChart N k).point) (MulAction.orbit (N.VertexGauge k) A) := by
  have := N.gaugeAlgebra_isDomain k
  exact (recouplingChart N k).isOpen_class (fun D => D.rigidAt (h D)) A

/-- For fixed fusion multiplicities, the actual tensor categories of graded vector spaces
coming from infinitesimally rigid recouplings admit finitely many representatives,
up to `k`-linear monoidal equivalence. -/
theorem finite_rigid_recoupling_categories :
    ∃ T : Finset (N.Recoupling k), (∀ A ∈ T, A.InfinitesimallyRigid) ∧
      ∀ D : N.Recoupling k, D.InfinitesimallyRigid → ∃ A ∈ T,
        ∃ E : A.Space ≌ D.Space, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨T, hT, cover⟩ := N.finite_rigid_recouplings k
  refine ⟨T, hT, fun D hD => ?_⟩
  obtain ⟨A, hA, hg⟩ := cover D hD
  exact ⟨A, hA, A.equivalent_of_mem_orbit hg⟩

end CatLib.FusionMultiplicity.Rules
