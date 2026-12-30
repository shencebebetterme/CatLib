/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:55:11 +08:00
-/
import integrations.gln.CurveTransfer
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import CatLib.FusionCategory.Frobenius.FiniteFieldReduction

/-! # Point tests from global function fields

The test curves specify finite ramification, surjectivity on fundamental
groups and the images of forward Frobenius elements. The density and
companion theorems are applied to these data.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands Filter

variable {A G V : Type} [Group A] [TopologicalSpace A]
  [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ : ℕ} {D : Set A}

/-- A finite exceptional set is allowed even if the monodromy
happens to be unramified at some omitted places. -/
structure TestCurve (D : Set A) (p ℓ : ℕ) where
  k : Type
  K : Type
  [baseField : Field k]
  [finite : Finite k]
  [field : Field K]
  [alg : Algebra k K]
  global : B.IsFunField k K
  hp : (p : k) ≠ 0
  hl : (ℓ : k) ≠ 0
  map : GK K →* A
  cont : Continuous map
  onto : Function.Surjective map
  omitPlaces : Set (P k K)
  few : omitPlaces.Finite
  unramified : ∀ v ∉ omitPlaces, (places k K).Unramified map v
  images : ∀ v ∉ omitPlaces, ∀ g ∈ (places k K).frobenius v, map g ∈ D

attribute [instance] TestCurve.baseField TestCurve.finite TestCurve.field TestCurve.alg

namespace TestCurve

variable (C : TestCurve D p ℓ)

def points : Set (GK C.K) :=
  {x | ∃ v ∉ C.omitPlaces, ∃ g ∈ (places C.k C.K).frobenius v,
    ∃ m : ℕ, 0 < m ∧ g^m = x}

theorem test (pow : ∀ a ∈ D, ∀ n : ℕ, 0 < n → a^n ∈ D) : Set.MapsTo C.map C.points D := by
  rintro _ ⟨v,hv,g,hg,m,hm,rfl⟩
  rw [map_pow]
  exact pow _ (C.images v hv g hg) _ hm

theorem ramified : ((places C.k C.K).ramified C.map).Finite :=
  C.few.subset fun _ h => by
    by_contra hn
    exact h (C.unramified _ hn)

end TestCurve

/-- Join two tests by curves with a common auxiliary test. -/
structure ThroughCurves (D : Set A) (p ℓ : ℕ) : Prop where
  nonempty : D.Nonempty
  through : CommonTests D fun x y => ∃ C : TestCurve D p ℓ,
    x ∈ C.map '' C.points ∧ y ∈ C.map '' C.points

/-- The earlier condition, one curve through each pair, suffices. -/
theorem ThroughCurves.of_pairs (ne : D.Nonempty)
    (pairs : ∀ x ∈ D, ∀ y ∈ D, ∃ C : TestCurve D p ℓ,
      x ∈ C.map '' C.points ∧ y ∈ C.map '' C.points) : ThroughCurves D p ℓ :=
  ⟨ne,CommonTests.of_pairs pairs⟩

variable {S : Set G} {r : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {B : Type} [Group B] [TopologicalSpace B] {φ : B ≃ₜ* B}

variable (V κ ι) in
/-- On the special fiber we specify curves over finite fields,
congruences of traces, and a trace formula in each coefficient field.
There is no hypothesis on companions, purity or density of Frobenius. -/
structure Tests (A' : ArithmeticAction φ) (X : FrobeniusPoints A'.Total) : Prop where
  curves : ThroughCurves X.forward p ℓ
  near : ∀ ρ : Representation ℂ A'.Total V, PlaceContinuous κ.toRingHom ρ →
    ρ.IsIrreducible → determinantFinite ρ → NearIdentity ι.toRingHom X.forward ρ
  source : X.Weights V A'.embed κ
  target : X.Weights V A'.embed ι

variable (V ι) in
/-- Finite-field data for a target place with the function-field theorems removed. -/
def Input (S : Set G) (r : ℕ) : Prop :=
  ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (κ : ℂ ≃+* PadicAlgCl p),
    ∃ᶠ q : ℕ in atTop, ∃ (B : ProfiniteGrp) (s : geometric S r →* B) (φ : B ≃ₜ* B),
      q.Prime ∧ Continuous s ∧ Function.Surjective s ∧ OnCovers q s ∧
      ∀ A : ArithmeticAction (frobeniusPower φ (period V S r)),
        ∃ X : FrobeniusPoints A.Total, Tests V κ ι A X

open External ColoredBraid Module Sphere in
/-- The remaining special-fiber data for the exceptional places in §4. -/
def PeriodicInput : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ w : Fin n → I,
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V), 4 ≤ finrank ℂ V → Profile.TraceCase ρ →
    ∀ r : ℕ, 0 < r → Admissible (twists (stabilizer w)) r ρ →
    (testWords ρ).Nonempty →
    ∀ F : TraceField ρ, ∀ v ∈ F.primes, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ↑ℓ ∈ v.asIdeal →
      ∀ ι : ℂ ≃+* PadicAlgCl ℓ, Above F v ι.toRingHom →
        Input V ι (twists (stabilizer w)) r

end CatLib.Frobenius.Gln
