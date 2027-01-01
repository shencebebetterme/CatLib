/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:42:30 +08:00
-/
import integrations.gln.ParameterCuts

/-! # Finite quotient data for the modular comparison

The upper representation is trivial on every wild inertia element.
In particular the wild subgroup may be fixed independently of the
coefficient depth.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open External External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line

variable {p : ℕ} [Finite k] {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V}

open Rational
local notation "Fr" => External.Companion.frobenius
variable {m : ℕ}
variable (A : ThreePointSystem ℓ p k V ρ) {g h : geometric k} {i j : ℕ}

open Cv
variable {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
    {F : AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ)}
    {w : Sat k (RatFunc k) (PadicAlgCl ℓ)} {r : ℕ}
open Polynomial
variable {A} (B : ArithmeticCuts A)

def FiniteData (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ))
    (p d n : ℕ) (w : Sat k (RatFunc k) (PadicAlgCl ℓ)) : Prop :=
  ∃ L : MRep (absolute k) (Fin d) (seriesCut ℓ n),
    IsOpenKernelRepresentation ⊤
      (InertiaOff₂ (Tripod.cuts k) ∪ WildInertiaOver p (Tripod.cuts k)) L ∧
    (∀ g, (L g).det = 1) ∧ ∀ v, (L (frX v)⁻¹).charpoly =
      (((w v).map fun x => X - C (s.entry x)).prod).map (seriesReduce ℓ n)

variable [CharP k p]

theorem tame_open (ne : ℓ ≠ p) {d : ℕ} (e : Slots ℓ V ⊕ Fin 1 ≃ Fin d) (n : ℕ) :
    IsOpenKernelRepresentation ⊤
      (InertiaOff₂ (Tripod.cuts k) ∪ WildInertiaOver p (Tripod.cuts k)) (B.normalized e n) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  refine ⟨⟨map_one _,fun _ _ _ _ => map_mul _ _ _⟩,?_,?_⟩
  · simp only [Subgroup.mem_top,true_and]
    exact B.open_kernel e n
  rintro g _ (t|⟨⟨W,h,_,i⟩,u⟩)
  · obtain ⟨x,a,rfl⟩ := Tripod.off_inert ne t
    exact B.unramified_normalized e n x a
  obtain ⟨x,_,rfl⟩ := Tripod.special_inert ne h i
  have : CompactSpace (absolute k) := geometric_compact
  have := disconnected k
  exact B.tame e n x ((primary_iff _).mpr u)

theorem Parameters.finite_data (ne : ℓ ≠ p) (b : Parameters A s w)
    (e : r+1 = finrank (SeriesClosure ℓ) V) (n : ℕ) :
    FiniteData s p (r+2) n w := by
  obtain ⟨B⟩ := A.cuts
  let t : Slots ℓ V ⊕ Fin 1 ≃ Fin (r+2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,← e])
  refine ⟨B.normalized t n,tame_open B ne t n,normalized_det (B.rep n) t,fun v => ?_⟩
  obtain ⟨g,f,z⟩ := (b v).2.2
  rw [← f,Parameters.polynomial B b v z]
  exact B.normalized_cut t g v.deg n

end Modular

open Lean in
run_cmd do
  for name in [``Modular.tame_open, ``Modular.Parameters.finite_data] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
