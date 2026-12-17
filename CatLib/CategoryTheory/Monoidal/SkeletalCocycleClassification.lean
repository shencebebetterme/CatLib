/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:54:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SkeletalCocycleFunctor
public import CatLib.CategoryTheory.Monoidal.AssociatorGaugeTorsor
public import CatLib.CategoryTheory.Monoidal.AssociatorOuterAction
public import CatLib.GroupTheory.PullbackTorsor

/-! # Classification with a fixed coefficient group (EGNO 2.6.1)

The associators need not be normalized. The action of the grading group on
the coefficients is trivial and functors fix those coefficients. We first
keep the map on objects fixed and then allow relabeling by automorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.SkeletalCocycle
open CategoryTheory groupCohomology
universe u
variable {G H A : Type u} [Group G] [Group H] [CommGroup A]
  {ω : G → G → G → A} {η : H → H → H → A}
  (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) (f : G →* H)

local notation "F" => functor hω hη f
local notation "P" => (fun a b c => η (f a) (f b) (f c))
local notation "J" => AssociatorGauge.Gauge ω P

/-- The necessary and sufficient condition on f in the corrected Proposition 2.6.1(ii). -/
theorem nonempty_monoidal_iff :
    Nonempty (F).Monoidal ↔ hω.cohomologyClass = (hη.comap f).cohomologyClass :=
  (monoidal_iff hω hη f).trans (hω.cohomologyClass_eq_iff (hη.comap f)).symm

/-- The class of a strong monoidal structure on the functor with degree map f. -/
def structureClass (m : (F).Monoidal) : AssociatorGauge.Classes ω P :=
  AssociatorGauge.classOf ((gaugeEquiv hω hη f).symm m)

theorem structureClass_surjective : Function.Surjective (structureClass hω hη f) := by
  intro x
  obtain ⟨j, rfl⟩ := Quotient.exists_rep x
  refine ⟨gaugeEquiv hω hη f j, ?_⟩
  rw [structureClass, Equiv.symm_apply_apply]
  rfl

/-- EGNO 2.6.1(ii). The class space is a torsor once the two H³ classes agree. -/
@[instance_reducible] def structureClassTorsor
    (h : hω.cohomologyClass = (hη.comap f).cohomologyClass) :
    AddTorsor (H2 (trivialAssociatorCoefficients G A)) (AssociatorGauge.Classes ω P) :=
  letI : Nonempty J := (AssociatorGauge.nonempty_gauge_iff hω (hη.comap f)).mpr h
  AssociatorGauge.classesTorsor ω P

/-- The components of a monoidal isomorphism solve (2.33), and each solution
determines a unique such isomorphism. Here the structures are arbitrary. -/
def isoCoordinates (m n : (F).Monoidal) :
    MonoidalIso hω hη f m n ≃ AssociatorGauge.Iso
      ((gaugeEquiv hω hη f).symm m).val ((gaugeEquiv hω hη f).symm n).val := by
  have e := isoEquiv hω hη f ((gaugeEquiv hω hη f).symm m) ((gaugeEquiv hω hη f).symm n)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  exact e

/-- EGNO 2.6.1(i). The actual monoidal natural isomorphisms carry the H¹ action
when an isomorphism exists. -/
@[instance_reducible] def monoidalIsoTorsor (m n : (F).Monoidal)
    [Nonempty (MonoidalIso hω hη f m n)] :
    AddTorsor (H1 (trivialAssociatorCoefficients G A)) (MonoidalIso hω hη f m n) :=
  let e := isoCoordinates hω hη f m n
  letI := e.nonempty_congr.mp inferInstance
  pullbackAddTorsor e (AssociatorGauge.isoTorsor _ _)

/-- The H² torsor distinguishes precisely the monoidal isomorphism classes. -/
theorem structureClass_eq_iff (m n : (F).Monoidal) :
    structureClass hω hη f m = structureClass hω hη f n ↔
      Nonempty (MonoidalIso hω hη f m n) :=
  (AssociatorGauge.classOf_eq_iff _ _).trans (isoCoordinates hω hη f m n).nonempty_congr.symm

/-- Equivalent to the isomorphism criterion, in cohomology rather than cochains. -/
theorem monoidalIso_iff_ratio_zero (j l : J) :
    Nonempty (MonoidalIso hω hη f (gaugeEquiv hω hη f j) (gaugeEquiv hω hη f l)) ↔
      (l.ratio_cocycle j).cohomologyClass = 0 := by
  rw [(isoEquiv hω hη f j l).nonempty_congr, ← l.coordinate_eq_iff j l, l.coordinate_self]
  rfl

section Orbits
variable {ν : G → G → G → A} (hν : IsAssociatorCocycle ν)

/-- EGNO 2.6.1(iii). The coefficient group remains fixed, while equivalences can
relabel objects. Inner relabelings act trivially on third cohomology. -/
theorem equivalent_iff_outerOrbit :
    (∃ E : SkeletalCocycle ω hω ≌ SkeletalCocycle ν hν,
      FixesCoefficients E.functor ∧ Nonempty E.functor.Monoidal) ↔
    hω.outerOrbit = hν.outerOrbit :=
  (equivalent_iff hω hν).trans (hω.outerOrbit_eq_iff hν).symm

/-- Associators with the pentagon proof, for fixed grading and coefficient groups. -/
abbrev Associators (G A : Type u) [Group G] [CommGroup A] :=
  {w : G → G → G → A // IsAssociatorCocycle w}

/-- Relabeling and monoidal equivalence are allowed, keeping coefficients fixed. -/
def equivalenceRel (G A : Type u) [Group G] [CommGroup A] : Setoid (Associators G A) :=
  Setoid.ker (fun w => w.property.outerOrbit)

/-- This quotient identifies exactly the monoidally equivalent categories of §2.6. -/
theorem class_eq_iff :
    Quotient.mk (equivalenceRel G A) ⟨ω, hω⟩ = Quotient.mk _ ⟨ν, hν⟩ ↔
    (∃ E : SkeletalCocycle ω hω ≌ SkeletalCocycle ν hν,
      FixesCoefficients E.functor ∧ Nonempty E.functor.Monoidal) :=
  Quotient.eq.trans (equivalent_iff_outerOrbit hω hν).symm

/-- The orbit classification is a bijection, including realization of every orbit. -/
def classification (G A : Type u) [Group G] [CommGroup A] :
    Quotient (equivalenceRel G A) ≃ AssociatorOrbit G A :=
  Setoid.quotientKerEquivOfSurjective (fun w : Associators G A => w.property.outerOrbit)
    (fun ξ => by
      obtain ⟨w, h, hw⟩ := exists_associatorCocycle_of_orbit ξ
      exact ⟨⟨w, h⟩, hw⟩)

@[simp] theorem classification_mk :
    classification G A (Quotient.mk _ ⟨ω, hω⟩) = hω.outerOrbit := rfl

end Orbits
end CatLib.SkeletalCocycle
