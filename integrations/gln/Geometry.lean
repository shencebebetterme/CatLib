/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:14:47 +08:00
-/
import integrations.gln.Main
import integrations.gln.CurveTower
import integrations.gln.Irreducible
import CatLib.FusionCategory.Frobenius.RigidFiber

/-! # Application to Theorem 1.1 using geometry and transfer of rigidity -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion Filter

variable {G B V : Type} [Group G] [Group B] [TopologicalSpace B]
  {φ : B ≃ₜ* B} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ} {S : Set G} {r : ℕ}

variable (V κ ι) in
/-- No Frobenius companion, congruence, or trace field is assumed. -/
structure Geometry [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
    (A : ArithmeticAction φ) (X : FrobeniusPoints A.Total) : Prop where
  curves : ThroughCurves X.forward p ℓ
  cover : X.Exhaustive
  bounded : DegreeCurves X p
  tower : CurveTower (A := ProfiniteGrp.of A.Total) p ℓ X.forward
  rigidity : CarriesRigidity V A.embed X.forward κ ι

theorem Geometry.tests [Group.FG G] [IsTopologicalGroup B] [CompactSpace B]
    [TotallyDisconnectedSpace B] {s : G →* B} {A : ArithmeticAction φ}
    {X : FrobeniusPoints A.Total} (h : Geometry V κ ι A X) (d : DenseRange s) :
    RigidTests V κ ι A X := by
  have en := h.curves.enough curveTheorems.langlands X.powers
  refine ⟨en,?_,?_,h.rigidity⟩
  · intro π c ir det
    have u := en.unitsAt d c ir det ι
    have lifts := h.tower.lifts curveTheorems d c (MonoidHom.id _) continuous_id u
      (en.pure d c ir det ι)
    obtain ⟨E,fin,tr⟩ := trace_field d h.curves h.cover h.bounded c ir det ι
    exact lifts.near E tr
  obtain ⟨x,hx⟩ := h.curves.nonempty
  obtain ⟨_,C,_⟩ := h.curves.through.one x hx
  exact fun _ _ c ir det t poly => C.irreducible curveTheorems.langlands d c ir det t poly

variable (V ι) in
/-- Geometry at an exceptional place after the function-field and tower arguments. -/
def GeometricInput (S : Set G) (r : ℕ) : Prop :=
  ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (κ : ℂ ≃+* PadicAlgCl p),
    ∃ᶠ q : ℕ in atTop, ∃ (B : ProfiniteGrp) (s : geometric S r →* B) (φ : B ≃ₜ* B),
      q.Prime ∧ Continuous s ∧ Function.Surjective s ∧ OnCovers q s ∧
      ∀ A : ArithmeticAction (frobeniusPower φ (period V S r)),
        ∃ X : FrobeniusPoints A.Total, Geometry V κ ι A X

open External ColoredBraid Module Sphere in
/-- The remaining special-fiber data for the exceptional places in §4. -/
def PeriodicGeometry : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ w : Fin n → I,
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 4 ≤ finrank ℂ V → Profile.TraceCase ρ →
    ∀ r : ℕ, 0 < r → Admissible (twists (stabilizer w)) r ρ →
    (testWords ρ).Nonempty →
    ∀ F : TraceField ρ, ∀ v ∈ F.primes, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ↑ℓ ∈ v.asIdeal →
      ∀ ι : ℂ ≃+* PadicAlgCl ℓ, Above F v ι.toRingHom →
        GeometricInput V ι (twists (stabilizer w)) r

theorem GeometricInput.input [Group.FG G] (h : GeometricInput V ι S r) :
    RigidInput V ι S r := by
  refine h.mono fun p ⟨hp,κ,u⟩ => ⟨hp,κ,u.mono ?_⟩
  rintro q ⟨P,s,φ,hq,c,surj,covers,t⟩
  have a : Comparison q s := ⟨hq,c,surj,covers.retains⟩
  refine ⟨P,s,φ,hq,c,surj,covers,fun A => ?_⟩
  obtain ⟨X,g⟩ := t A
  exact ⟨X,(g.tests a.dense).realized a.dense⟩

theorem PeriodicGeometry.input (h : PeriodicGeometry) : Sphere.PeriodicRigid := by
  intro I n hn w V _ _ _ ρ d test r hr adm words F v hv ℓ _ m ι a
  have := stabilizer_fg w
  exact (h hn w ρ d test r hr adm words F v hv ℓ m ι a).input

theorem theorem11_of_geometry (arithmetic : PeriodicGeometry) (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  Palcoux.theorem11_standard_of_remaining (Sphere.PeriodicRigid.localBounds arithmetic.input)
    three sec inj

open Lean in
run_cmd do
  for name in [``transfer_reducible, ``InertiaPresentation.factor, ``Presentation.lift, ``CurveTower.lifts,
      ``TestCurve.geometric, ``CurveTheorems.geometric_tests, ``theorem11_of_geometry] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
