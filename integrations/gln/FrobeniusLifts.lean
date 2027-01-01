/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:03:50 +08:00
-/
import integrations.gln.ClosedPointTransports
import integrations.gln.AugmentedRoots
import integrations.gln.NormalizedLifts

/-! # The actual residue Satake parameters at all unramified places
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

def Parameters (A : ThreePointSystem ℓ p k V ρ)
    (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ))
    (w : Sat k (RatFunc k) (PadicAlgCl ℓ)) : Prop :=
  ∀ v, (∀ x ∈ w v, x ∈ s.O) ∧ (w v).prod = 1 ∧
    ∃ g, step A g v.deg = frX v ∧ (w v).map s.val = augmentedRoots A g v.deg

variable [CharP k p] (ne : ℓ ≠ p)

include ne in
theorem parameters_exists (ps : Place s) :
    ∃ w, Parameters A s w := by
  have t (v : P k (RatFunc k)) : ∃ W : Multiset (PadicAlgCl ℓ), (∀ x ∈ W, x ∈ s.O) ∧
      W.prod = 1 ∧ ∃ g, step A g v.deg = frX v ∧ W.map s.val = augmentedRoots A g v.deg := by
    obtain ⟨g,e,_⟩ := standard_step A ne v
    obtain ⟨W,l,u,h⟩ := normalized_lifts ps _ _ (augmented_prod A g v.deg)
    exact ⟨W,l,u,g,e,h⟩
  choose w hw using t
  exact ⟨w,hw⟩

def firstValue (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ))
    (w : Sat k (RatFunc k) (PadicAlgCl ℓ)) (v : P k (RatFunc k)) :=
  ((w v).map s.val).sum

omit [CharP k p] in
theorem Parameters.lifts (b : Parameters A s w)
    (e : r+1 = finrank (SeriesClosure ℓ) V) :
    Lifts s F (r+2) w (firstValue s w) := by
  refine ⟨fun v _ => ⟨?_,(b v).2.1⟩,fun v _ => ⟨(b v).1,rfl⟩⟩
  obtain ⟨g,_,eq⟩ := (b v).2.2
  rw [← Multiset.card_map s.val,eq,augmented_card,← e]

include ne in
theorem Parameters.augmented (h : ∀ v : P k (RatFunc k), v.val ∈ Tripod.cuts k → v ∈ F.S)
    (b : Parameters A s w) : Augmented A F.T (firstValue s w) := by
  intro v hv m g q
  have good : v.val ∉ Tripod.cuts k := fun z => hv (Finset.mem_insert_of_mem (h v z))
  obtain ⟨em,y⟩ := point_step A (v := v) (g := g) q
  subst m
  obtain ⟨a,e,eq⟩ := (b v).2.2
  obtain ⟨c,t,u⟩ := standard_step A ne v
  rw [t,← e] at u
  obtain ⟨T,i⟩ := point_conjugate A ne good u y
  rw [firstValue,eq,← augmented_eq A i,augmented_sum]

include ne in
theorem compare_parameters (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (h : ∀ v : P k (RatFunc k), v.val ∈ Tripod.cuts k → v ∈ F.S)
    (P : Place s) (e : r+1 = finrank (SeriesClosure ℓ) V) (b : Parameters A s w)
    (c : LocalComparison s F (w.mul (chS F.pi F.ch)) r) : Compared A := by
  obtain ⟨j⟩ := padic_iso ℓ
  exact ⟨_,_,s,F,w,r,firstValue s w,⟨j.symm⟩,P,hF,Parameters.lifts A b e,
    Parameters.augmented A ne h b,c⟩

end Modular

open Lean in
run_cmd do
  for name in [``Modular.parameters_exists, ``Modular.Parameters.lifts, ``Modular.Parameters.augmented,
      ``Modular.compare_parameters] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
