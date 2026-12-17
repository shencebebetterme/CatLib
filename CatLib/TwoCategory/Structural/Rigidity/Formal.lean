/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:20:15 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Choices
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Formal rigidity of pointed pentagonators

Hensel's lemma gives unique lifts of group-order roots when the order
is invertible on the special fibre. This applies to the full formal
power series ring. Both the equivalence of models and the comparing
tensorator modification can be chosen to restrict to the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

open IsLocalRing
universe u

section Henselian
variable {G R k : Type u} [Group G] [Fintype G] [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] [Field k]

/-- Specialization is bijective on fourth cohomology over Henselian local rings
of residue characteristic prime to the group order. -/
def henselianFourth (f : R →+* k) (surj : Function.Surjective f)
    (order : (Fintype.card G : k) ≠ 0) :
    groupCohomology (trivialAssociatorCoefficients G Rˣ) 4 ≃
      groupCohomology (trivialAssociatorCoefficients G kˣ) 4 :=
  fourthEquiv (surjective_residue_units f surj) (liftsPowerRoots_of_henselian f surj order)

end Henselian

section Series
variable {k G H : Type*} [Field k] [Group G] [Group H]

/-- Reduction of a unit series to its invertible constant term. -/
def residue (k : Type*) [Field k] : (PowerSeries k)ˣ →* kˣ :=
  Units.map PowerSeries.constantCoeff.toMonoidHom

/-- Constant series on units. -/
def constant (k : Type*) [Field k] : kˣ →* (PowerSeries k)ˣ :=
  Units.map PowerSeries.C.toMonoidHom

@[simp] theorem residue_constant (x : kˣ) : residue k (constant k x) = x := by
  apply Units.ext
  exact PowerSeries.constantCoeff_C (x : k)

theorem surj_residue (k : Type*) [Field k] : Function.Surjective (residue k) :=
  fun x => ⟨constant k x,residue_constant x⟩

/-- Formal Hensel lifting of a prescribed root. -/
theorem series_roots {n : ℕ} (hn : (n : k) ≠ 0) : LiftsPowerRoots (residue k) n := by
  let : IsAdicComplete (maximalIdeal (PowerSeries k)) (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  exact liftsPowerRoots_of_henselian PowerSeries.constantCoeff
    (fun x => ⟨PowerSeries.C x,by simp⟩) hn

/-- Erase all positive-degree coefficients of the pentagon modification. -/
def undeformed (M : Model G (PowerSeries k)ˣ) : Model G (PowerSeries k)ˣ :=
  mapModel (constant k) (mapModel (residue k) M)

/-- Every formal pentagonator is monoidally biequivalent to its constant
specialization, by an identity-degree equivalence trivial on the closed fibre. -/
theorem formal_rigidity_of_order [Fintype G] (order : (Fintype.card G : k) ≠ 0)
    (M : Model G (PowerSeries k)ˣ) :
    ∃ E : MonoidalBiequivalence M (undeformed M),
      E.degree = MonoidHom.id G ∧ ∀ a b c, residue k (E.gauge.iso.scalar a b c) = 1 := by
  have red (a b c d : G) : residue k (M.scalar a b c d) =
      residue k ((undeformed M).scalar a b c d) := by simp [undeformed]
  obtain ⟨F,h⟩ := gauge_same_reduction (series_roots order) red
  exact ⟨⟨_,F,(relabel_biequivalence_iff _ _).mpr Function.bijective_id⟩,rfl,h⟩

/-- Over any field of characteristic zero, no formal deformation of
a finite-group scalar pentagonator changes its monoidal equivalence class. -/
theorem formal_rigidity [Finite G] [CharZero k] (M : Model G (PowerSeries k)ˣ) :
    ∃ E : MonoidalBiequivalence M (undeformed M),
      E.degree = MonoidHom.id G ∧ ∀ a b c, residue k (E.gauge.iso.scalar a b c) = 1 := by
  let := Fintype.ofFinite G
  exact formal_rigidity_of_order (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') M

/-- With source, target and degree homomorphism fixed, two formal comparisons
agreeing on the closed fibre differ by a modification trivial there. -/
theorem formal_map_rigidity [Finite G] [CharZero k]
    {M : Model G (PowerSeries k)ˣ} {N : Model H (PowerSeries k)ˣ} {l : G →* H}
    (F K : Gauge M N l) (red : mapGauge (residue k) F = mapGauge (residue k) K) :
    ∃ t : Change F K, ∀ a b, residue k (t.iso.scalar a b) = 1 := by
  let := Fintype.ofFinite G
  exact change_same_reduction (surj_residue k)
    (series_roots (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) red

end Series

/-- Cohomological version, with no assumption that the ground field is algebraically closed. -/
def seriesFourth (G k : Type u) [Group G] [Fintype G] [Field k] [CharZero k] :
    groupCohomology (trivialAssociatorCoefficients G (PowerSeries k)ˣ) 4 ≃
      groupCohomology (trivialAssociatorCoefficients G kˣ) 4 :=
  fourthEquiv (surj_residue k) (series_roots (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))

end CatLib.TwoCategory.Structural.Rigidity
