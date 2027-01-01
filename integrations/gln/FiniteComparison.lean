/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:51:45 +08:00
-/
import integrations.gln.FiniteGaloisData

/-! # The finite congruence form of the remaining comparison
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

/-- The same two kernels and the same set of places are used at every
coefficient depth. Only the finite Galois input varies with the depth. -/
def FiniteComparison (p : ℕ) (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ))
    (F : AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ))
    (w : Sat k (RatFunc k) (PadicAlgCl ℓ)) (r : ℕ) : Prop :=
  ∀ Wh : Fam k (RatFunc k) (r+2) → PadicAlgCl ℓ, Sph F (w.mul (chS F.pi F.ch)) Wh →
    ∃ (T : Finset (P k (RatFunc k))) (t t' : Fam k (RatFunc k) (r+1))
      (κ κ' : Fam k (RatFunc k) (r+1) → PadicAlgCl ℓ),
      Kap F t κ ∧ κ t = 1 ∧ Kap F t' κ' ∧
      ∀ n : ℕ, FiniteData s p (r+2) (n+1) w →
        ∀ x ∉ T, ∀ ξ y, IsAdelicFamily y →
          s.congruent (n+1) (WhittakerCosetSum 1 Wh κ (gx F x ξ) y)
            (WhittakerCosetSum (cy (r+2) (RatFunc k)) Wh κ' (gx F x ξ) y)

variable {A}

theorem FiniteComparison.local_test [CharP k p] (ne : ℓ ≠ p)
    (b : Parameters A s w) (e : r+1 = finrank (SeriesClosure ℓ) V)
    (q : FiniteComparison p s F w r) :
    LocalComparison s F (w.mul (chS F.pi F.ch)) r := by
  intro Wh h
  obtain ⟨T,t,t',κ,κ',u,y,v,d⟩ := q Wh h
  exact ⟨T,t,t',κ,κ',u,y,v,fun x hx ξ z hz => s.equal_of_congruent
    (fun n => d n (b.finite_data ne e _) x hx ξ z hz)⟩

/-- This test uses no infinite-image Galois systems. The lifted local
parameters have integral coefficients and determinant one. -/
def FiniteTests (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (r : ℕ), 2 ≤ r →
    ∀ (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)), Place s → Compatible s →
    ∀ w : Sat k (RatFunc k) (PadicAlgCl ℓ),
      (∀ v, (∀ x ∈ w v, x ∈ s.order) ∧ (w v).prod = 1 ∧ (w v).card = r+2) →
      ∀ D : FrameFamily k ℓ r, ∃ n, FiniteComparison p s (D.frame n) w r

theorem FiniteTests.residue (ne : ℓ ≠ p) (h : FiniteTests ℓ p) : ResidueTests ℓ p := by
  intro k _ _ _ V _ _ _ ρ A D
  have size := A.rank
  have e := D.rank
  obtain ⟨n,t⟩ := h k D.r (by omega) D.s D.place D.compatible D.w (fun v => by
    obtain ⟨g,_,u⟩ := (D.parameters v).2.2
    exact ⟨D.parameters.integral v,(D.parameters v).2.1,by
      rw [← Multiset.card_map D.s.val,u,augmented_card,← e]⟩) D.family
  exact ⟨n,t.local_test ne D.parameters e⟩

theorem finite_residue (h : Unbounded (fun ℓ _ p => FiniteTests ℓ p)) :
    Unbounded (fun ℓ _ p => ResidueTests ℓ p) := by
  intro ℓ _ b N
  obtain ⟨p,hp,u,c⟩ := h ℓ b (max ℓ N)
  exact ⟨p,hp,(le_max_right ℓ N).trans_lt u,c.residue ((le_max_left ℓ N).trans_lt u).ne⟩

theorem finite_all_lengths (h : Unbounded (fun ℓ _ p => FiniteTests ℓ p))
    (hr : 0 < r) : AllLengths r :=
  residue_all_lengths (finite_residue h) hr

theorem finite_ordered (h : Unbounded (fun ℓ _ p => FiniteTests ℓ p)) :
    OrderedForms ∧ OrderedBoundary :=
  residue_ordered (finite_residue h)

end Modular

open Lean in
run_cmd do
  for name in [``Modular.FiniteComparison.local_test, ``Modular.FiniteTests.residue, ``Modular.finite_residue,
      ``Modular.finite_all_lengths, ``Modular.finite_ordered] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
