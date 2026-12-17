/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:07:05 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.Recoupling
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # The fusion locus of the associator scheme

The affine scheme also allows recouplings whose tensor products need not
admit duals. Its fusion locus consists of the points where the actual
category of graded vector spaces is rigid. Over an algebraically closed
field of characteristic zero every such point is infinitesimally rigid.
The normalized gauge orbits are finite in number and clopen for the
induced Zariski topology.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorem 2.28 and §7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CatLib.Affine

namespace Affine.OrbitChart

variable {k A B X : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {r : Setoid X} (P : OrbitChart k A B r) [IsDomain B] [IsNoetherianRing A]
    [IsAlgClosed k] [Algebra.FiniteType k B] (S : Set X) (h : ∀ x ∈ S, P.RigidAt x)

include h

/-- On any subset of rigid points the restricted orbit relation has finite quotient. -/
theorem finite_quotient_on : Finite (Quotient (r.comap (Subtype.val : S → X))) := by
  obtain ⟨T, hT, cover⟩ := P.finite_representatives S h
  let f : T → Quotient (r.comap (Subtype.val : S → X)) :=
    fun z => Quotient.mk _ ⟨z.val, hT z.val z.property⟩
  refine Finite.of_surjective f ?_
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  obtain ⟨t, ht, hr⟩ := cover x.val x.property
  exact ⟨⟨t, ht⟩, Quotient.sound (r.symm hr)⟩

/-- Within a rigid subset the vanishing ideal of a class cuts out exactly that class. -/
theorem isClosed_class_on (x : S) :
    @IsClosed S (TopologicalSpace.induced Subtype.val (pointTopology P.point))
      {y : S | r y.val x.val} := by
  let π : X → PrimeSpectrum A := fun y => ⟨RingHom.ker (P.point y), RingHom.ker_isPrime _⟩
  let := pointTopology P.point
  have hc : Continuous π := continuous_induced_dom
  have he : {y : S | r y.val x.val} =
      (π ∘ Subtype.val) ⁻¹' PrimeSpectrum.zeroLocus (RingHom.ker (P.orbitMap x.val) : Set A) :=
    Set.ext fun y => P.rel_iff_ker_le (h _ x.property) (h _ y.property)
  rw [he]
  exact (PrimeSpectrum.isClosed_zeroLocus _).preimage (hc.comp continuous_subtype_val)

/-- Each orbit is open in the induced topology on any rigid subset.
There is no rigidity hypothesis at points outside `S`. -/
theorem isOpen_class_on (x : S) :
    @IsOpen S (TopologicalSpace.induced Subtype.val (pointTopology P.point))
      {y : S | r y.val x.val} := by
  let := pointTopology P.point
  let s := r.comap (Subtype.val : S → X)
  have : Finite (Quotient s) := P.finite_quotient_on S h
  have he : {y : S | r y.val x.val}ᶜ = ⋃ z ∈ {z : Quotient s | z ≠ Quotient.mk s x},
      {y : S | r y.val z.out.val} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hy => ⟨Quotient.mk s y, fun e => hy (@Quotient.exact _ s _ _ e),
      @Quotient.exact _ s _ _ (Quotient.out_eq (Quotient.mk s y)).symm⟩, ?_⟩
    rintro ⟨z, hz, hy⟩ hyx
    exact hz (z.out_eq.symm.trans (Quotient.sound (r.trans (r.symm hy) hyx)))
  rw [← isClosed_compl_iff, he]
  exact (Set.toFinite _).isClosed_biUnion fun z _ => P.isClosed_class_on S h z.out

end Affine.OrbitChart

namespace FusionMultiplicity.Rules
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type) [Field k]

/-- Recouplings whose actual tensor category `A.Space` has duals.
The other fusion-category axioms follow from the graded-vector-space model. -/
def fusionLocus : Set (N.Recoupling k) := {A | Nonempty (RigidCategory A.Space)}

/-- Transport of duals makes the fusion locus a union of entire gauge orbits. -/
theorem mem_fusionLocus_of_mem_orbit {A B : N.Recoupling k}
    (hA : A ∈ N.fusionLocus k) (hB : B ∈ MulAction.orbit (N.VertexGauge k) A) :
    B ∈ N.fusionLocus k := by
  obtain ⟨d⟩ := hA
  have h : A ∈ MulAction.orbit (N.VertexGauge k) B :=
    (MulAction.orbitRel (N.VertexGauge k) (N.Recoupling k)).symm hB
  obtain ⟨E, _, ⟨m⟩⟩ := B.equivalent_of_mem_orbit h
  exact ⟨rigidCategoryOfEquivalence E.toAdjunction⟩

/-- The subspace topology pulled back from the spectrum of the associator algebra. -/
@[instance_reducible] def fusionLocusTopology : TopologicalSpace (N.fusionLocus k) :=
  TopologicalSpace.induced Subtype.val (pointTopology (recouplingChart N k).point)

/-- Gauge equivalence restricted to the fusion locus. -/
def fusionGaugeRel : Setoid (N.fusionLocus k) :=
  (MulAction.orbitRel (N.VertexGauge k) (N.Recoupling k)).comap Subtype.val

variable [IsAlgClosed k] [CharZero k]

/-- Every fusion point fills its component infinitesimally. -/
theorem rigidAt_of_mem_fusionLocus (A : N.Recoupling k) (h : A ∈ N.fusionLocus k) :
    (recouplingChart N k).RigidAt A := by
  obtain ⟨d⟩ := h
  exact A.rigidAt A.infinitesimallyRigid_of_rigid

/-- Only finitely many normalized gauge classes of fusion recouplings occur. -/
theorem finite_fusion_orbits : Finite (Quotient (N.fusionGaugeRel k)) := by
  have := N.gaugeAlgebra_isDomain k
  exact (recouplingChart N k).finite_quotient_on _ (N.rigidAt_of_mem_fusionLocus k)

/-- Choose representatives inside the fusion locus, with linear monoidal
equivalences between the actual categories of graded vector spaces. -/
theorem finite_fusion_recoupling_categories :
    ∃ T : Finset (N.Recoupling k), (∀ B ∈ T, B ∈ N.fusionLocus k) ∧
      ∀ A ∈ N.fusionLocus k, ∃ B ∈ T,
        ∃ E : A.Space ≌ B.Space, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  have := N.gaugeAlgebra_isDomain k
  obtain ⟨T, hT, cover⟩ := (recouplingChart N k).finite_representatives _
    (N.rigidAt_of_mem_fusionLocus k)
  refine ⟨T, hT, fun A hA => ?_⟩
  obtain ⟨B, hB, h⟩ := cover A hA
  exact ⟨B, hB, A.equivalent_of_mem_orbit
    ((MulAction.orbitRel (N.VertexGauge k) (N.Recoupling k)).symm h)⟩

/-- The orbit of a fusion recoupling is relatively closed on the fusion locus. -/
theorem isClosed_fusion_orbit (A : N.fusionLocus k) :
    @IsClosed _ (N.fusionLocusTopology k)
      {B : N.fusionLocus k | B.val ∈ MulAction.orbit (N.VertexGauge k) A.val} := by
  have := N.gaugeAlgebra_isDomain k
  exact (recouplingChart N k).isClosed_class_on _ (N.rigidAt_of_mem_fusionLocus k) A

/-- Every normalized gauge orbit of a fusion recoupling is Zariski open
among the solutions whose tensor categories admit duals. -/
theorem isOpen_fusion_orbit (A : N.fusionLocus k) :
    @IsOpen _ (N.fusionLocusTopology k)
      {B : N.fusionLocus k | B.val ∈ MulAction.orbit (N.VertexGauge k) A.val} := by
  have := N.gaugeAlgebra_isDomain k
  exact (recouplingChart N k).isOpen_class_on _ (N.rigidAt_of_mem_fusionLocus k) A

end FusionMultiplicity.Rules
end CatLib
