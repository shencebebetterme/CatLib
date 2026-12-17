/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:13:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GaloisDegrees
public import CatLib.FusionCategory.Grading.BimoduleProjector

/-! # Pure degree of simple bimodules for a central Galois algebra

A simple bimodule P is a summand of the free left bimodule on its right
module. The Galois isomorphism decomposes that free bimodule into
distinct twists. Projection onto some twist is nonzero on P and the
relation defining the degree descends along this monomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory Limits MonoidalCategory CentralMonObj Bimodule FusionGrading
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k C G : Type*} [Field k] [Category* C] [FusionCategory k C] [Group G]
    (A : Mon C) [CentralMonObj A.X] (ρ : G →* End A) [Finite G] [IsIso (canonicalMap A ρ)]
    (sep : IsSeparableAlgebraObject A.X) (central : IsCentralAction A ρ)

/-- Under the central crossing, the free bimodule maps onto the homogeneous
twists by the projections of the module Galois isomorphism. -/
def homogeneousProjection (P : Bimod A A) (g : G) :
    outer A (right P) ⟶ homogeneousBimod A ρ central g (right P) :=
  outerAction A (homogeneousBimod A ρ central g (right P))

include sep in
theorem homogeneousProjection_ext {P : Bimod A A} {Y : C}
    {s t : Y ⟶ A.X ⊗ P.X}
    (h : ∀ g, s ≫ (homogeneousProjection A ρ central P g).hom =
      t ≫ (homogeneousProjection A ρ central P g).hom) : s = t := by
  apply (cancel_mono ((crossing A.X).β P.X).hom).mp
  apply chargeProjection_ext A ρ sep (right P)
  intro g
  rw [Category.assoc,Category.assoc]
  exact h g

variable [Abelian (Bimod A A)] (P : Bimod A A) [Simple P]

omit [CentralMonObj A.X] in
private theorem carrier_nonzero : 𝟙 P.X ≠ 0 := by
  intro h
  apply id_nonzero P
  apply Bimod.hom_ext
  rw [Bimod.id_hom',bimod_zero_hom,h]

include sep in
/-- Distinct Galois projections cannot agree on a nonzero object. -/
theorem degree_unique {g h : G} (a : IsDegree A ρ g P) (b : IsDegree A ρ h P) : g = h := by
  have eq : chargeProjection A ρ (right P) g = chargeProjection A ρ (right P) h :=
    (cancel_epi ((crossing A.X).β P.X).hom).mp (a.symm.trans b)
  by_contra ne
  apply carrier_nonzero A P
  change 𝟙 (right P).A = 0
  rw [← chargeInclusion_projection A ρ sep (right P) g, eq,
    chargeInclusion_projection_ne A ρ sep (right P) ne]

include sep central in
theorem exists_degree [Projective P] [Injective P] : ∃ g, IsDegree A ρ g P := by
  let f := outerAction A P
  have nz : f ≠ 0 := by
    intro h
    have z : P.actLeft = 0 := by
      change f.hom = 0
      rw [h,bimod_zero_hom]
    apply carrier_nonzero A P
    have t := P.one_actLeft
    rw [z,comp_zero] at t
    rw [← (λ_ P.X).inv_hom_id, ← t, comp_zero]
  let := epi_of_nonzero_to_simple nz
  let s := Projective.factorThru (𝟙 P) f
  have nonzero : ∃ g, s ≫ homogeneousProjection A ρ central P g ≠ 0 := by
    by_contra! all
    have z : s = 0 := by
      apply Bimod.hom_ext
      rw [bimod_zero_hom]
      apply homogeneousProjection_ext A ρ sep central (P := P)
      intro g
      change (s ≫ homogeneousProjection A ρ central P g).hom = _
      rw [all g,bimod_zero_hom,zero_comp]
    exact id_nonzero P (by rw [← Projective.factorThru_comp (𝟙 P) f, show
      Projective.factorThru (𝟙 P) f = 0 from z, zero_comp])
  obtain ⟨g,hg⟩ := nonzero
  let j := s ≫ homogeneousProjection A ρ central P g
  let := mono_of_nonzero_from_simple hg
  have : Mono j.hom := by
    let r := Injective.factorThru (𝟙 P) j
    have hr : j.hom ≫ r.hom = 𝟙 P.X := congrArg Bimod.Hom.hom
      (Injective.comp_factorThru (𝟙 P) j)
    exact mono_of_mono_fac hr
  exact ⟨g,(degree_homogeneousBimod A ρ central g (right P)).of_mono j⟩

end CatLib.GaloisAlgebra
