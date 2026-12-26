/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.AlgebraicTopology.Quasicategory.LeftFibration.Basic
public import CatLib.HigherCategory.Infinity.CoCartesianTransport
public import CatLib.HigherCategory.Infinity.SliceLifting
public import CatLib.HigherCategory.Infinity.SubcomplexGlue
public import CatLib.HigherCategory.SimplicialSet.EdgeExtension.Basic
public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public section
/-! # Reversed left fibrations lift homotopies from the end `1` -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- The opposite of a left fibration is a right fibration. -/
theorem isRightFibration_op (hq : leftFibrations q) : IsRightFibration (opFunctor.map q) := by
  intro n i hi σ₀ τ h
  have hl : HasLiftingProperty
      (Λ[n + 1, i.rev] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι q :=
    hq _ ⟨i.rev, by simpa [← Fin.rev_zero] using Fin.rev_lt_rev.2 hi⟩
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  have : HasLiftingProperty (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
      (opFunctor.map q) := by
    refine (HasLiftingProperty.iff_of_arrow_iso_left
      (JoyalHorn.opHornArrowIso i.rev ≪≫ eqToIso (by rw [Fin.rev_rev])) _).1 ?_
    refine ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq (opFunctor.preimage a)
        (Λ[n + 1, i.rev] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι q (opFunctor.preimage b) :=
      ⟨opFunctor.map_injective (by simpa using sq.w)⟩
    refine ⟨⟨⟨opFunctor.map sq'.lift, ?_, ?_⟩⟩⟩
    · rw [← Functor.map_comp, sq'.fac_left, Functor.map_preimage]
    · rw [← Functor.map_comp, sq'.fac_right, Functor.map_preimage]
  have sq : CommSq σ₀ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (opFunctor.map q) τ :=
    ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end InfinityCat
