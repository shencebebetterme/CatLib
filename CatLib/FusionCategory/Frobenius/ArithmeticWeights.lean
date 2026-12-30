/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:44:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CurvePlaces
public import CatLib.FusionCategory.Frobenius.AdicCohomology

/-! # Weight zero systems on the arithmetic group

The weight input is attached to the geometric group of the special
fiber. Its statement involves only the arithmetic point classes and
continuous cohomology. The comparison with the peripheral kernel on
the original discrete group is proved separately at each place.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module

variable {G A B V : Type} [Group G] [Group A] [Group B] [TopologicalSpace A]
  [TopologicalSpace B] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ q r : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

/-- The forward Frobenius tests are independent of the coefficients.
Multiplicity in the point sums counts rational points. -/
structure FrobeniusPoints (A : Type) [Group A] where
  forward : Set A
  powers : ∀ a ∈ forward, ∀ n : ℕ, 0 < n → a^n ∈ forward
  points : ℕ → Multiset A
  mem : ∀ m, 0 < m → ∀ a ∈ points m, a ∈ forward
  high : ℝ
  middle : ℝ
  pos : 0 < middle
  gap : middle < high

namespace FrobeniusPoints

variable (X : FrobeniusPoints A)

def tests (d : Dense X.forward) : PointTests A where
  tests := {a | a ∈ X.forward ∨ a⁻¹ ∈ X.forward}
  dense := d.mono fun _ h => Or.inl h
  pts := X.points
  mem m hm a ha := ⟨Or.inl (X.mem m hm a ha),Or.inr (by rw [inv_inv]; exact X.mem m hm a ha)⟩
  high := X.high
  middle := X.middle
  pos := X.pos
  gap := X.gap

/-- Only ask for the trace formula for semisimple systems of weight
zero and finite determinant on the arithmetic group. -/
def Weights (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (e : B →* A)
    (κ : ℂ ≃+* PadicAlgCl p) : Prop :=
  ∀ ρ : Representation ℂ A V, PlaceContinuous κ.toRingHom ρ →
    ρ.IsSemisimpleRepresentation → determinantFinite ρ → (∀ x ∈ X.forward, PureAt ρ x) →
    ∃ P : WeightExpansion X.high X.middle (degreeZero (pull ρ e))
      (finrank ℂ (adicH1 κ.toRingHom ((pull ρ e).linHom (pull ρ e)))),
      ∀ m : ℕ, 0 < m → P.moment m =
        ((X.points m).map (fun a => character ρ a * character ρ a⁻¹)).sum

variable {X} {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ} {e : B →* A}
  {S : Set G} {s : geometric S r →* B} {ρ τ : Representation ℂ A V}

theorem agree (d : Dense X.forward)
    (h : ∀ x ∈ X.forward, (ρ x).charpoly = (τ x).charpoly) :
    ∀ x ∈ (X.tests d).tests, character ρ x = character τ x := by
  intro x hx
  rcases hx with hx|hx
  · exact character_of_charpoly (h x hx)
  have u := inverse_of_charpoly (h _ hx)
  rw [inv_inv] at u
  exact character_of_charpoly u

theorem Weights.formula [Group.FG G] [T2Space B] [ContinuousInv B]
    (w : X.Weights V e κ) (d : Dense X.forward)
    (h : OnCovers q s) (u : Comparison q s) (hq : p.Coprime q) (hr : 0 < r)
    (ce : Continuous e) (c : PlaceContinuous κ.toRingHom ρ)
    (ss : ρ.IsSemisimpleRepresentation) (det : determinantFinite ρ)
    (pure : ∀ x ∈ X.forward, PureAt ρ x) :
    (X.tests d).TraceFormula (e.comp (s.comp (project S r))) S ρ := by
  have cont : PlaceContinuous κ.toRingHom (pull ρ e) := c.comp ce
  have wt := w ρ c ss det pure
  rw [degreeZero_dense u.dense cont,h.h1 u hq hr cont] at wt
  exact wt

end FrobeniusPoints

variable {φ : B ≃ₜ* B} {A' : ArithmeticAction φ}
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ} {S : Set G} {s : geometric S r →* B}

variable (V κ ι) in
/-- Arithmetic tests for one special fiber. The curves, congruences
and weights are specified separately. -/
structure FiberTests (A' : ArithmeticAction φ) (X : FrobeniusPoints A'.Total) : Prop where
  curves : EnoughCurves X.forward p ℓ
  near : ∀ ρ : Representation ℂ A'.Total V, PlaceContinuous κ.toRingHom ρ →
    ρ.IsIrreducible → determinantFinite ρ → NearIdentity ι.toRingHom X.forward ρ
  weights_source : X.Weights V A'.embed κ
  weights_target : X.Weights V A'.embed ι

theorem FiberTests.transfer [Group.FG G] [IsTopologicalGroup B] [T2Space B]
    {X : FrobeniusPoints A'.Total} (f : FiberTests V κ ι A' X)
    (h : OnCovers q s) (u : Comparison q s) (hp : p.Coprime q) (hl : ℓ.Coprime q)
    (hr : 0 < r) {π : Representation ℂ G V} (adm : Admissible S r π)
    {ρ : Representation ℂ A'.Total V}
    (src : Source (A'.embed.comp (s.comp (project S r))) κ.toRingHom π ρ) :
    ∃ τ : Representation ℂ A'.Total V, Transfer (A'.embed.comp (s.comp (project S r)))
      (X.tests f.curves.dense) κ.toRingHom ι.toRingHom S π ρ τ := by
  have irr : ρ.IsIrreducible := irreducible_of_pull _ (src.restrict.symm ▸ adm.irr :
    (pull ρ (A'.embed.comp (s.comp (project S r)))).IsIrreducible)
  have ss : ρ.IsSemisimpleRepresentation := by
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    have : IsSimpleModule (MonoidAlgebra ℂ A'.Total) ρ.asModule := inferInstance
    infer_instance
  obtain ⟨τ,c,t,d,z⟩ := f.curves.companion u.dense X.powers src.cont irr src.det
    (f.near ρ src.cont irr src.det)
  have a := f.curves.pure u.dense src.cont irr src.det ι
  have b : ∀ x ∈ X.forward, PureAt τ x := by
    intro x hx
    unfold PureAt
    rw [← z x hx]
    exact a x hx
  exact ⟨τ,src.restrict,src.cont,c,d,(A'.normal u.dense).semisimple c t,
    FrobeniusPoints.agree _ z,
    f.weights_source.formula _ h u hp hr A'.continuous_embed src.cont ss src.det a,
    f.weights_target.formula _ h u hl hr A'.continuous_embed c t d b⟩

end CatLib.Frobenius.External.Companion
