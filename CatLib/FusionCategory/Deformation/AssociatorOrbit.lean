/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:40:47 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorGaugeAlgebra

/-! # The orbit morphism of an associator

For every point `A` of the associator scheme, the gauge action gives a
morphism of affine schemes `g ↦ g • A`. Its pullback is `A.orbitMap`.
We verify the formula on all algebra-valued points.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open Matrix Slots
open scoped Kronecker

variable {I M R S : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [CommRing R] [CommRing S] (f : R →+* S) (u : N.VertexGauge R)

omit [Fintype I] in
theorem map_vertex (a b c : I) :
    GeneralLinearGroup.map f (N.vertexAction R a b c u) =
      N.vertexAction S a b c (mapGauge f u) := by
  unfold vertexAction
  split
  · apply Units.ext
    ext i j
    change f (extend (fun i => N.allows a b c i) _ i j) =
      extend (fun i => N.allows a b c i) _ i j
    simp only [extend,Matrix.of_apply]
    split_ifs <;> first | rfl | simp
  · exact map_one (GeneralLinearGroup.map f)

omit [Fintype I] [DecidableEq I] in
theorem Slots.map_pair (g h : (Matrix M M R)ˣ) :
    GeneralLinearGroup.map f (GeneralLinearGroup.kronecker g h) =
      GeneralLinearGroup.kronecker (GeneralLinearGroup.map f g) (GeneralLinearGroup.map f h) := by
  apply Units.ext
  ext i j
  exact map_mul f (g.val i.1 j.1) (h.val i.2 j.2)

omit [Fintype I] in
theorem map_leftGauge (a b c d x : I) :
    GeneralLinearGroup.map f (N.leftGauge R a b c d x u) =
      N.leftGauge S a b c d x (mapGauge f u) := by
  simp [leftGauge,map_pair,map_vertex]

omit [Fintype I] in
theorem map_rightGauge (a b c d y : I) :
    GeneralLinearGroup.map f (N.rightGauge R a b c d y u) =
      N.rightGauge S a b c d y (mapGauge f u) := by
  simp [rightGauge,map_pair,map_vertex]

omit [Fintype I] [DecidableEq I] in
theorem Slots.map_changeBasis (g h : (SlotPair M R)ˣ) (A : SlotPair M R) :
    f.mapMatrix (changeBasis g h A) = changeBasis (GeneralLinearGroup.map f g)
      (GeneralLinearGroup.map f h) (f.mapMatrix A) := by
  rw [changeBasis,map_mul,map_mul]
  rfl

namespace Recoupling

@[simp] theorem map_forward (A : N.Recoupling R) (a b c d x y : I) :
    (A.map f).forward a b c d x y = f.mapMatrix (A.forward a b c d x y) := rfl

@[simp] theorem map_backward (A : N.Recoupling R) (a b c d x y : I) :
    (A.map f).backward a b c d x y = f.mapMatrix (A.backward a b c d x y) := rfl

/-- The action commutes with extension of scalars, including reduction
of the coefficients modulo an arbitrary ideal. -/
theorem map_smul (A : N.Recoupling R) :
    (u • A).map f = mapGauge f u • A.map f := by
  apply ext_blocks
  · funext a b c d x y
    simp only [map_forward,smul_forward,gaugeForward,map_changeBasis,map_leftGauge,map_rightGauge]
  · funext a b c d x y
    simp only [map_backward,smul_backward,gaugeBackward,map_changeBasis,map_leftGauge,map_rightGauge]

variable (A : N.Recoupling R)

/-- Pull back an associator coordinate along the orbit morphism `g ↦ g • A`. -/
def orbitMap : N.AssociatorAlgebra R →ₐ[R] N.GaugeAlgebra R :=
  (N.universalGauge R • A.map (algebraMap R (N.GaugeAlgebra R))).specialize R

variable [Algebra R S]

/-- Specializing the orbit morphism gives the actual gauge action over `S`. -/
theorem specialize_comp_orbitMap (g : N.VertexGauge S) :
    (gaugeSpecialize R g).comp A.orbitMap =
      (g • A.map (algebraMap R S)).specialize R := by
  apply (N.associatorAlgebraEquiv R S).injective
  rw [associatorAlgebraEquiv_comp,orbitMap]
  have h {T : Type} [CommRing T] [Algebra R T] (B : N.Recoupling T) :
      N.associatorAlgebraEquiv R T (B.specialize R) = B :=
    (N.associatorAlgebraEquiv R T).apply_symm_apply B
  rw [h,h,map_smul]
  have hg : mapGauge (gaugeSpecialize R g).toRingHom (N.universalGauge R) = g :=
    (N.gaugeAlgebraEquiv R S).apply_symm_apply g
  rw [hg]
  have he : (gaugeSpecialize R g).toRingHom.comp (algebraMap R (N.GaugeAlgebra R)) =
      algebraMap R S := RingHom.ext (gaugeSpecialize R g).commutes
  rw [← he]
  rfl

/-- The pointed orbit morphism sends the identity gauge to `A`. -/
@[simp] theorem gaugeIdentity_comp_orbitMap :
    (N.gaugeIdentity R).comp A.orbitMap = A.specialize R := by
  rw [gaugeIdentity,specialize_comp_orbitMap,one_smul]
  rfl

end Recoupling
end CatLib.FusionMultiplicity.Rules
