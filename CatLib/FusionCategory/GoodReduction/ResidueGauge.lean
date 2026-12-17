/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:18:36 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MixedSmallExtension
public import CatLib.FusionCategory.Deformation.RecouplingRigidity

/-! # The tangent criterion for a lifted pentagon

The orbit scheme over the local base is tested on algebra-valued
points of its special fiber. Infinitesimal rigidity of the residue
recoupling gives exactly the required tangent surjectivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CatLib.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M}

section Naturality
variable (R : Type) [CommRing R] {S T : Type} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]

theorem specialize_map (A : N.Recoupling S) (g : S →ₐ[R] T) :
    g.comp (A.specialize R) = (A.map g.toRingHom).specialize R := by
  apply (N.associatorAlgebraEquiv R T).injective
  rw [associatorAlgebraEquiv_comp]
  exact (congrArg (fun D : N.Recoupling S => D.map g.toRingHom)
    ((N.associatorAlgebraEquiv R S).apply_symm_apply A)).trans
      ((N.associatorAlgebraEquiv R T).apply_symm_apply _).symm

theorem gaugeSpecialize_map (u : N.VertexGauge S) (g : S →ₐ[R] T) :
    g.comp (gaugeSpecialize R u) = gaugeSpecialize R (mapGauge g.toRingHom u) := by
  apply (N.gaugeAlgebraEquiv R T).injective
  change mapGauge g.toRingHom (N.gaugeAlgebraEquiv R S ((N.gaugeAlgebraEquiv R S).symm u)) =
    N.gaugeAlgebraEquiv R T ((N.gaugeAlgebraEquiv R T).symm _)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Naturality

namespace Recoupling
variable {R k : Type} [CommRing R] [Field k] [Algebra R k]

/-- Tangent surjectivity also applies to an arbitrary residue vector
space in place of the one-dimensional ideal of dual numbers. -/
theorem rigidOver_small (D : N.Recoupling k) (rig : D.InfinitesimallyRigid)
    {Z : Type} [CommRing Z] [Algebra k Z] (x : Z →ₐ[k] k)
    (small : IsSmallAt x (AlgHom.id k k)) : D.RigidOver x := by
  let := N.gaugeAlgebra_formallySmooth k
  apply (D.rigidOver_iff x).mpr
  intro p hp
  exact (D.infinitesimallyRigid_iff.mp rig).lift_small small
    (fun a => ⟨algebraMap k Z a,x.commutes a⟩) p (N.gaugeIdentity k) rfl
    (hp.trans D.gaugeIdentity_comp_orbitMap.symm)

/-- Lifting in the tangent spaces of the special fiber. -/
theorem liftsResidueTangents (A : N.Recoupling R)
    (rig : (A.map (algebraMap R k)).InfinitesimallyRigid) :
    LiftsResidueTangents A.orbitMap ((Algebra.ofId R k).comp (N.gaugeIdentity R)) := by
  intro Z _ _ x small
  let := ((algebraMap k Z).comp (algebraMap R k)).toAlgebra
  intro p hp
  let y : Z →ₐ[R] k :=
    { x.toRingHom with commutes' := fun t => x.commutes (algebraMap R k t) }
  obtain ⟨D,rfl⟩ := (N.associatorAlgebraEquiv R Z).symm.surjective p
  have eq : y.comp (D.specialize R) =
      ((Algebra.ofId R k).comp (N.gaugeIdentity R)).comp A.orbitMap := AlgHom.ext hp
  rw [specialize_map,AlgHom.comp_assoc,gaugeIdentity_comp_orbitMap,specialize_map] at eq
  have red : D.map x.toRingHom = A.map (algebraMap R k) :=
    (N.associatorAlgebraEquiv R k).symm.injective eq
  obtain ⟨u,hu,ud⟩ := rigidOver_small _ rig x small D red
  refine ⟨gaugeSpecialize R u,?_,?_⟩
  · have eq' : y.comp (gaugeSpecialize R u) =
        (Algebra.ofId R k).comp (N.gaugeIdentity R) := by
      have hu' : mapGauge y.toRingHom u = 1 := hu
      rw [gaugeSpecialize_map,hu',gaugeIdentity,gaugeSpecialize_map,map_one]
    exact DFunLike.congr_fun eq'
  · rw [specialize_comp_orbitMap]
    exact congrArg (fun E : N.Recoupling Z => E.specialize R) ud

end Recoupling
end CatLib.FusionMultiplicity.Rules
