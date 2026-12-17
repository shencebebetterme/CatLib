/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:04:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundedRigidity
public import CatLib.FusionCategory.Frobenius.CoefficientSection
public import CatLib.FusionCategory.GoodReduction.ResidueGauge

/-! # Specialization of a fusion associator orbit

A point of the pentagon scheme over a subring of an extension
field belongs generically to the orbit of a fixed fusion point.
Its special fiber is rigid by the vacuum product. Infinitesimal
rigidity at the two points then upgrades vanishing of the orbit
equations to actual gauge equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionMultiplicity FusionMultiplicity.Rules IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k L : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [IsAlgClosed L]

theorem fusion_specialization {R : Type} [CommRing R] [Algebra k R] [Algebra k L]
    (f : R →ₐ[k] L) (hf : Function.Injective f) (g : R →ₐ[k] k)
    (P : N.RigidForm k) (A : N.Recoupling R)
    (h : A.map f.toRingHom ∈ MulAction.orbit (N.VertexGauge L) (P.data.map (algebraMap k L))) :
    A.map g.toRingHom ∈ MulAction.orbit (N.VertexGauge k) P.data := by
  have he : (P.map (algebraMap k R)).map f.toRingHom = P.map (algebraMap k L) := by
    rw [RigidForm.map_comp, show f.toRingHom.comp (algebraMap k R) = algebraMap k L from
      RingHom.ext f.commutes]
  have hg : A.map f.toRingHom ∈ MulAction.orbit (N.VertexGauge L)
      ((P.map (algebraMap k R)).map f.toRingHom).data := by
    rw [he]
    exact h
  obtain ⟨Q,hq,_⟩ := bounded_rigidForm f.toRingHom hf _ A hg
  have hs : A.map g.toRingHom ∈ N.fusionLocus k := by
    rw [← hq]
    exact ⟨(Q.map g.toRingHom).rigid⟩
  have := N.gaugeAlgebra_isDomain k
  apply ((recouplingChart N k).rel_iff_ker_le
    (N.rigidAt_of_mem_fusionLocus k P.data ⟨P.rigid⟩)
    (N.rigidAt_of_mem_fusionLocus k _ hs)).mpr
  intro a ha
  change P.data.orbitMap a = 0 at ha
  change (A.map g.toRingHom).specialize k a = 0
  have hz : A.specialize k a = 0 := by
    apply hf
    rw [map_zero, ← AlgHom.comp_apply, specialize_map]
    obtain ⟨u,hu⟩ := h
    rw [← hu, ← Recoupling.specialize_comp_orbitMap, AlgHom.comp_apply, ha, map_zero]
  rw [← specialize_map, AlgHom.comp_apply, hz, map_zero]

omit [IsAlgClosed k] in
theorem valuation_specialization (V : ValuationSubring L) (a : k →+* V)
    (P : N.RigidForm k) (A : N.Recoupling V)
    (h : A.map V.subtype ∈ MulAction.orbit (N.VertexGauge L) (P.data.map (V.subtype.comp a))) :
    A.map (residue V) ∈ MulAction.orbit (N.VertexGauge (ResidueField V))
      (P.data.map ((residue V).comp a)) := by
  obtain ⟨s,hs,ha⟩ := ValuedDescent.coefficient_section V a
  let : IsAlgClosed (ResidueField V) := ValuedDescent.closed_residue V
  let : CharZero (ResidueField V) := by
    constructor
    intro m n he
    apply Nat.cast_injective (R := k)
    apply ((residue V).comp a).injective
    rw [map_natCast, map_natCast, he]
  let : Algebra (ResidueField V) V := s.toAlgebra
  let : Algebra (ResidueField V) L := (V.subtype.comp s).toAlgebra
  let f : V →ₐ[ResidueField V] L := ⟨V.subtype, fun _ => rfl⟩
  let g : V →ₐ[ResidueField V] ResidueField V :=
    ⟨residue V, fun x => DFunLike.congr_fun hs x⟩
  apply fusion_specialization f (fun _ _ he => Subtype.ext he) g (P.map ((residue V).comp a)) A
  have eq : (algebraMap (ResidueField V) L).comp ((residue V).comp a) = V.subtype.comp a :=
    RingHom.ext fun x => congrArg V.subtype (ha x)
  change A.map V.subtype ∈ MulAction.orbit (N.VertexGauge L)
    (P.data.map ((algebraMap (ResidueField V) L).comp ((residue V).comp a)))
  rw [eq]
  exact h

end CatLib.Frobenius
