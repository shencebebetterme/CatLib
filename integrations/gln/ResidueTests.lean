/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:07:21 +08:00
-/
import integrations.gln.PrimeFrames

/-! # The two ordered tests from a residue identity on the rational line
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

/-- This package is supplied by the proof. No comparison of Whittaker
sums is built into the choice of auxiliary data. -/
structure Auxiliary (A : ThreePointSystem ℓ p k V ρ) where
  r : ℕ
  rank : r+1 = finrank (SeriesClosure ℓ) V
  s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)
  place : Place s
  compatible : Compatible s
  w : Sat k (RatFunc k) (PadicAlgCl ℓ)
  parameters : Parameters A s w
  family : FrameFamily k ℓ r

theorem auxiliary [CharP k p] (ne : ℓ ≠ p) : Nonempty (Auxiliary A) := by
  obtain ⟨s,t,c⟩ := compatible_place ℓ
  obtain ⟨w,u⟩ := parameters_exists A ne t
  let r := finrank (SeriesClosure ℓ) V - 1
  obtain ⟨B⟩ := frameFamily k ne r
  exact ⟨⟨r,Nat.sub_add_cancel (le_trans (by decide) A.rank),s,t,c,w,u,B⟩⟩

variable {A}

def Auxiliary.test (D : Auxiliary A) (n : ℕ) : Prop :=
  let F := D.family.frame n
  LocalComparison D.s F (D.w.mul (chS F.pi F.ch)) D.r

theorem Auxiliary.compared [CharP k p] (ne : ℓ ≠ p) {D : Auxiliary A}
    (h : D.test n) : Compared A :=
  compare_parameters A ne (D.family.admissible n).1
    (fun v => (D.family.cuts n v).mpr) D.place D.rank D.parameters h

theorem Auxiliary.finite [CharP k p] (ne : ℓ ≠ p) {D : Auxiliary A}
    (h : D.test n) : (range ρ).Finite :=
  A.finite_of_bounded (same_degree_density k) ((Auxiliary.compared ne h).bound ne)

/-- For each such system a single depth suffices. -/
def ResidueTests (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (V : Type) [AddCommGroup V]
    [Module (SeriesClosure ℓ) V] [FiniteDimensional (SeriesClosure ℓ) V]
    (ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V)
    (A : ThreePointSystem ℓ p k V ρ) (D : Auxiliary A), ∃ n, D.test n

theorem residue_comparisons (h : Unbounded (fun ℓ _ p => ResidueTests ℓ p)) :
    Unbounded (fun ℓ _ p => Comparisons ℓ p) := by
  intro ℓ _ b N
  obtain ⟨p,hp,u,c⟩ := h ℓ b (max ℓ N)
  have ne := ((le_max_left ℓ N).trans_lt u).ne
  refine ⟨p,hp,(le_max_right ℓ N).trans_lt u,?_⟩
  intro k _ _ _ V _ _ _ ρ A
  obtain ⟨D⟩ := auxiliary A ne
  obtain ⟨n,t⟩ := c k V ρ A D
  exact Auxiliary.compared ne t

theorem residue_all_lengths (h : Unbounded (fun ℓ _ p => ResidueTests ℓ p))
    (hr : 0 < r) : AllLengths r :=
  all_lengths_of_bounded (comparison_bound (residue_comparisons h)) hr

theorem residue_ordered (h : Unbounded (fun ℓ _ p => ResidueTests ℓ p)) :
    OrderedForms ∧ OrderedBoundary :=
  comparison_ordered (residue_comparisons h)

end Modular

open Lean in
run_cmd do
  for name in [``Modular.auxiliary, ``Modular.Auxiliary.compared, ``Modular.Auxiliary.finite,
      ``Modular.residue_comparisons, ``Modular.residue_all_lengths, ``Modular.residue_ordered] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
