/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:19:27 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MixedFormalRigidity
public import CatLib.FusionCategory.GoodReduction.ResidueGauge
public import CatLib.FusionCategory.Rigidity.NonzeroDimension
public import CatLib.FusionCategory.Deformation.AssociatorEquivalence
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # EGNO 9.16.1, uniqueness of mixed-characteristic lifts

Two integral recouplings lifting the same special-fiber pentagon
differ by a single change of vertex bases reducing to the identity.
The special fiber may have arbitrary fusion multiplicities. Only
the residue field is required to be algebraically closed for the
categorical nonvanishing criterion. No coefficient field in the
complete local ring is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Recoupling
open CategoryTheory CatLib.Affine IsLocalRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {R k : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] (f : R →+* k) (surj : Function.Surjective f)

include surj

theorem gauge_of_common_reduction (A B : N.Recoupling R)
    (red : B.map f = A.map f) (rig : (A.map f).InfinitesimallyRigid) :
    ∃ u : N.VertexGauge R, mapGauge f u = 1 ∧ u • A = B := by
  let := f.toAlgebra
  let x := Algebra.ofId R k
  let : IsAdicComplete (RingHom.ker x) R := by
    change IsAdicComplete (RingHom.ker f) R
    rw [ker_eq_maximalIdeal f surj]
    infer_instance
  let := N.gaugeAlgebra_formallySmooth R
  have ht : LiftsResidueTangents A.orbitMap (x.comp (N.gaugeIdentity R)) :=
    A.liftsResidueTangents (k := k) rig
  have eq : x.comp (B.specialize R) = (x.comp (N.gaugeIdentity R)).comp A.orbitMap := by
    rw [AlgHom.comp_assoc,gaugeIdentity_comp_orbitMap,specialize_map,specialize_map]
    exact congrArg (fun D : N.Recoupling k => D.specialize R) red
  obtain ⟨g,hg,act⟩ := LiftsResidueTangents.formal_lift x surj ht (B.specialize R) eq
  obtain ⟨u,rfl⟩ := (N.gaugeAlgebraEquiv R R).symm.surjective g
  change x.comp (gaugeSpecialize R u) = x.comp (N.gaugeIdentity R) at hg
  change (gaugeSpecialize R u).comp A.orbitMap = B.specialize R at act
  rw [gaugeSpecialize_map,gaugeIdentity,gaugeSpecialize_map,map_one] at hg
  rw [specialize_comp_orbitMap] at act
  exact ⟨u,(N.gaugeAlgebraEquiv R k).symm.injective hg,
    (N.associatorAlgebraEquiv R R).symm.injective act⟩

/-- A rigid special fiber of nonzero dimension has at most one lift
up to integral gauge. The gauge reduces to the identity. -/
theorem unique_lift_of_dimension_ne_zero [IsAlgClosed k]
    (D : N.Recoupling k) [RigidCategory D.Space]
    (s : ∀ i : SimpleClass D.Space, i.rep ≅ (doubleDual D.Space).obj i.rep)
    (hn : categoricalDimOfIso k s ≠ 0)
    (A B : N.Recoupling R) (ha : A.map f = D) (hb : B.map f = D) :
    ∃ u : N.VertexGauge R, mapGauge f u = 1 ∧ u • A = B := by
  apply gauge_of_common_reduction f surj A B (hb.trans ha.symm)
  rw [ha]
  exact D.infinitesimallyRigid_of_dimension_ne_zero s hn

/-- After passage to any field, in particular to the fraction field,
the lifted categories are linearly tensor equivalent. -/
theorem equivalent_lifts_of_dimension_ne_zero [IsAlgClosed k]
    (D : N.Recoupling k) [RigidCategory D.Space]
    (s : ∀ i : SimpleClass D.Space, i.rep ≅ (doubleDual D.Space).obj i.rep)
    (hn : categoricalDimOfIso k s ≠ 0)
    (A B : N.Recoupling R) (ha : A.map f = D) (hb : B.map f = D)
    {K : Type} [Field K] (g : R →+* K) :
    ∃ E : (A.map g).Space ≌ (B.map g).Space,
      E.functor.Linear K ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨u,_,eq⟩ := unique_lift_of_dimension_ne_zero f surj D s hn A B ha hb
  apply equivalent_of_mem_orbit
  exact ⟨mapGauge g u,by rw [← eq,map_smul]⟩

end CatLib.FusionMultiplicity.Rules.Recoupling
