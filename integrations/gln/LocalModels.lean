/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:59:27 +08:00
-/
import integrations.gln.LocalFrobenius
import integrations.gln.BraidFrobenius
import CatLib.FusionCategory.Frobenius.MarkedFrobenius

/-! # Simultaneous marked braid models at a place

Fix the Frobenius lift and Teichmüller pair once for all ranks,
colors and powers. The geometric groups on both sides of the
meridian quotient are specified prime-to-p completions.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open ArtinBraid BraidPadding External.Companion
open PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open ColoredBraid Sphere

variable {p n : ℕ} [Fact p.Prime] {I : Type*}

/-- The place is a place of reduction, independently of both coefficient
places. The same pair is used throughout the configuration tower. -/
structure LocalPair (ι : ℂ ≃+* ℂ_[p]) where
  m : ProfiniteInt₃
  f : F2
  exponent : Exponent m p
  pair : IsGrothendieckTeichmullerPair m f
  localAction : AtPlace ι m f

theorem localPair_nonempty (ι : ℂ ≃+* ℂ_[p]) : Nonempty (LocalPair ι) := by
  obtain ⟨m,f,h,a,e⟩ := local_pair ι
  exact ⟨m,f,h,a,e⟩

namespace LocalPair

variable {ι : ℂ ≃+* ℂ_[p]} (L : LocalPair ι)

theorem exists_model (H : Subgroup (GroupOn n)) (h : (endpointPerm n).ker ≤ H) (r : ℕ) :
    ∃ M : MarkedFrobenius (twists H) r p, FromPair L.m L.f p H M.openAction := by
  obtain ⟨φ,a,d⟩ := meridians_of_pair (Fact.out : p.Prime) H h L.exponent L.pair
  obtain ⟨M,e⟩ := MarkedFrobenius.exists_of_action (Fact.out : p.Prime) r d
  exact ⟨M,e.symm ▸ a⟩

def model (w : Fin n → I) (r : ℕ) : MarkedFrobenius (twists (stabilizer w)) r p :=
  (L.exists_model _ (pure_le_stabilizer w) r).choose

theorem realizes (w : Fin n → I) (r : ℕ) :
    FromPair L.m L.f p (stabilizer w) (L.model w r).openAction :=
  (L.exists_model _ (pure_le_stabilizer w) r).choose_spec

theorem actions (w : Fin n → I) (r e : ℕ) :
    Nonempty ((L.model w r).OpenAction e) ∧ Nonempty ((L.model w r).QuotientAction e) := by
  have := External.stabilizer_fg w
  exact (L.model w r).actions e

end LocalPair

/-- Existence for every prime, with no auxiliary condition on the labels
or the ramification exponents. -/
theorem marked_models (p : ℕ) [Fact p.Prime] :
    ∃ (ι : ℂ ≃+* ℂ_[p]) (L : LocalPair ι), ∀ {n : ℕ} (w : Fin n → I) (r e : ℕ),
      FromPair L.m L.f p (stabilizer w) (L.model w r).openAction ∧
      Nonempty ((L.model w r).OpenAction e) ∧ Nonempty ((L.model w r).QuotientAction e) := by
  obtain ⟨ι⟩ := completed_place p
  obtain ⟨L⟩ := localPair_nonempty ι
  exact ⟨ι,L,fun w r e => ⟨L.realizes w r,L.actions w r e⟩⟩

open Lean in
run_cmd do
  for name in [``local_pair, ``LocalPair.exists_model, ``LocalPair.realizes, ``marked_models] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Braids
