/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:50:26 +08:00
-/
module

public import CatLib.GroupTheory.CohomologyMap
public import CatLib.GroupTheory.AssociatorTransgression
public import CatLib.GroupTheory.OuterAut
public import Mathlib.GroupTheory.GroupAction.Defs

/-! # Outer automorphisms and associator classes (EGNO 2.6.1(iii))

The coefficients have trivial G-action. Pullback is contravariant, so an
automorphism acts on the left by pullback along its inverse. Conjugation by
a group element acts trivially by the explicit two-cochain of §2.6. Thus
the action descends to Out(G), and equality in its orbit set is precisely
the condition on relabeling and gauge in equation (2.31).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false

universe u
variable {G A : Type u} [Group G] [CommGroup A]

/-- Third group cohomology with trivial coefficients in the abelian group A. -/
abbrev AssociatorH3 (G A : Type u) [Group G] [CommGroup A] : Type u :=
  groupCohomology (trivialAssociatorCoefficients G A) 3

/-- The pullback from Mathlib's functoriality of the inhomogeneous bar complex. -/
def associatorPullback (A : Type u) [CommGroup A] (f : G →* G) :
    Module.End (ULift.{u} ℤ) (AssociatorH3 G A) :=
  scalarPullback A f 3

/-- On a representative, pullback precomposes all three arguments. -/
theorem associatorPullback_class (f : G →* G) {ω : G → G → G → A}
    (h : IsAssociatorCocycle ω) :
    associatorPullback A f h.cohomologyClass = (h.comap f).cohomologyClass := by
  exact h.pullback_class f

/-- The left action of automorphisms uses inverse pullback. -/
def associatorAutAction (G A : Type u) [Group G] [CommGroup A] :
    MulAut G →* Module.End (ULift.{u} ℤ) (AssociatorH3 G A) where
  toFun e := associatorPullback A e.symm.toMonoidHom
  map_one' := by
    apply LinearMap.ext
    intro ξ
    obtain ⟨ω, h, rfl⟩ := exists_associatorCocycle_of_class ξ
    rw [associatorPullback_class]
    rfl
  map_mul' e d := by
    apply LinearMap.ext
    intro ξ
    obtain ⟨ω, h, rfl⟩ := exists_associatorCocycle_of_class ξ
    rw [Module.End.mul_apply, associatorPullback_class, associatorPullback_class,
      associatorPullback_class]

/-- EGNO footnote 7 in degree three, by the conjugation gauge. -/
theorem associatorAutAction_conj (x : G) :
    associatorAutAction G A (MulAut.conj x) = 1 := by
  apply LinearMap.ext
  intro ξ
  obtain ⟨ω, h, rfl⟩ := exists_associatorCocycle_of_class ξ
  change associatorPullback A (MulAut.conj x).symm.toMonoidHom h.cohomologyClass =
    h.cohomologyClass
  rw [associatorPullback_class, IsAssociatorCocycle.cohomologyClass_eq_iff]
  refine ⟨conjugationCochain ω x, ?_⟩
  have symm_eq : (MulAut.conj x).symm = rightConjugation x := by
    unfold rightConjugation
    rw [map_inv]
    rfl
  rw [symm_eq]
  exact conjugationCochain_gauge h x

/-- The induced linear action of the outer automorphism group on H³. -/
def associatorOuterAction (G A : Type u) [Group G] [CommGroup A] :
    OuterAut G →* Module.End (ULift.{u} ℤ) (AssociatorH3 G A) :=
  QuotientGroup.lift _ (associatorAutAction G A) (by
    rintro _ ⟨x, rfl⟩
    exact associatorAutAction_conj x)

instance associatorOuterMulAction : DistribMulAction (OuterAut G) (AssociatorH3 G A) :=
  DistribMulAction.compHom _ (associatorOuterAction G A)

theorem outerAut_smul_class (e : MulAut G) {ω : G → G → G → A}
    (h : IsAssociatorCocycle ω) :
    (QuotientGroup.mk e : OuterAut G) • h.cohomologyClass =
      (h.comap e.symm.toMonoidHom).cohomologyClass :=
  associatorPullback_class _ _

/-- The set H³(G,A)/Out(G) in EGNO 2.6.1(iii). -/
abbrev AssociatorOrbit (G A : Type u) [Group G] [CommGroup A] :=
  MulAction.orbitRel.Quotient (OuterAut G) (AssociatorH3 G A)

namespace IsAssociatorCocycle
variable {ω η : G → G → G → A}

/-- The class of an associator allowing relabeling of the grading group. -/
def outerOrbit (h : IsAssociatorCocycle ω) : AssociatorOrbit G A :=
  Quotient.mk _ h.cohomologyClass

/-- The orbit relation has exactly the pullback and gauge witnesses of equation (2.31). -/
theorem outerOrbit_eq_iff (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) :
    hω.outerOrbit = hη.outerOrbit ↔ ∃ f : G ≃* G,
      AssociatorCohomologous ω (fun a b c => η (f a) (f b) (f c)) := by
  unfold outerOrbit
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    rw [outerAut_smul_class] at hq
    exact ⟨e.symm, (hω.cohomologyClass_eq_iff _).mp hq.symm⟩
  · rintro ⟨f, hf⟩
    refine ⟨QuotientGroup.mk (f.symm : MulAut G), ?_⟩
    rw [outerAut_smul_class]
    exact ((hω.cohomologyClass_eq_iff (hη.comap f.toMonoidHom)).mpr hf).symm

end IsAssociatorCocycle

/-- Every orbit is represented by a multiplicative three-cocycle. -/
theorem exists_associatorCocycle_of_orbit (ξ : AssociatorOrbit G A) :
    ∃ (ω : G → G → G → A) (h : IsAssociatorCocycle ω), h.outerOrbit = ξ := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep ξ
  obtain ⟨ω, h, rfl⟩ := exists_associatorCocycle_of_class x
  exact ⟨ω, h, rfl⟩

end CatLib
