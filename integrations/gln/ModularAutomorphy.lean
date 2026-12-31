/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:22:15 +08:00
-/
import integrations.gln.ModularEigenvalues
import AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.RootsOfUnityConstant

/-! # The modular automorphy criterion for the unrestricted ordered tests

GLN's function-field Langlands correspondence has characteristic-zero
coefficients. The existence of the modular form in `Matches` is an
explicit input here. There is no automorphy hypothesis in the diagonal
theorem used for Frobenius divisibility.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open External External.Companion External.Companion.Specialization
open External.Companion.Specialization.Mixed External.Companion.Specialization.Mixed.Line
open Deformation Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {p ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]
    {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V}

/-- A modular cusp form of some level matching the first spherical
operator off a finite set of places. No bound on the level, multiplicity
one, or matching at ramified places is required. -/
def Matches (A : ThreePointSystem ℓ p k V ρ) : Prop :=
  let n := finrank (SeriesClosure ℓ) V
  ∃ (N : B.HDiv k (RatFunc k)) (φ : Fam k (RatFunc k) n → SeriesClosure ℓ)
    (sq : SeriesClosure ℓ) (Z : Set (P k (RatFunc k))),
    IsFiniteOrderCuspForm N φ ∧ (∃ g, IsAdelicFamily g ∧ φ g ≠ 0) ∧
    sq ^ 2 = Nat.card k ∧ Z.Finite ∧
    ∀ v ∉ Z, ∀ m (g : Rational.geometric k),
      PointOver v.val m (Rational.includeGeo k g * A.lift ^ m) →
      HeckeAt φ v 1 (sq ^ ((n - 1) * v.deg) * A.frobeniusTrace g m)

def Automorphy (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (V : Type) [AddCommGroup V]
    [Module (SeriesClosure ℓ) V] [FiniteDimensional (SeriesClosure ℓ) V]
    (ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V)
    (A : ThreePointSystem ℓ p k V ρ), Matches A

theorem nonzero [CharP k p] (ne : ℓ ≠ p) : (Nat.card k : SeriesClosure ℓ) ≠ 0 := by
  let := Fintype.ofFinite k
  obtain ⟨n,hp,hq⟩ := FiniteField.card k p
  have l : ℓ.Prime := Fact.out
  have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod ℓ) (SeriesClosure ℓ)) ℓ l.ne_zero
  rw [Nat.card_eq_fintype_card,hq,Nat.cast_pow]
  exact pow_ne_zero _ (fun e => ne ((Nat.prime_dvd_prime_iff_eq l hp).mp
    ((CharP.cast_eq_zero_iff _ ℓ p).mp e)))

theorem points [CharP k p] (ne : ℓ ≠ p) (A : ThreePointSystem ℓ p k V ρ) (b : Matches A) :
    A.atPoints := by
  obtain ⟨N,φ,sq,Z,c,nz,s,f,t⟩ := b
  refine ⟨_,f.image Subtype.val,?_⟩
  intro v hv m g e
  let w : P k (RatFunc k) :=
    ⟨v,KummerReductionSourceData.algebraMap_mem_valuationSubring_of_finite₂ v,e.1⟩
  have n := lt_of_lt_of_le (by decide : 0 < 3) A.rank
  exact trace_integral RatFuncLinearPrimes.isFunField (nonzero ne) n c nz s
    (t w (fun h => hv ⟨w,h,rfl⟩) m g e)

theorem closed_points (b : Unbounded (fun ℓ _ p => Automorphy ℓ p)) : ClosedPointTraces := by
  intro ℓ _ h N
  obtain ⟨p,hp,l,a⟩ := b ℓ h (max ℓ N)
  refine ⟨p,hp,(le_max_right ℓ N).trans_lt l,?_⟩
  intro k _ _ _ V _ _ _ ρ A
  exact points ((le_max_left ℓ N).trans_lt l).ne A (a k V ρ A)

theorem all_lengths (b : Unbounded (fun ℓ _ p => Automorphy ℓ p))
    {r : ℕ} (hr : 0 < r) : AllLengths r :=
  all_lengths_of_points (closed_points b) hr

theorem ordered (b : Unbounded (fun ℓ _ p => Automorphy ℓ p)) :
    OrderedForms ∧ OrderedBoundary :=
  ordered_of_points (closed_points b)

open Lean in
run_cmd do
  for name in [``Modular.points, ``Modular.closed_points, ``Modular.all_lengths,
      ``Modular.ordered] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
