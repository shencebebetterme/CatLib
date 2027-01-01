/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:01:56 +08:00
-/
import integrations.gln.WeilTransports

/-! # Transport at closed points of the three-punctured line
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

open PuncturedLineFrobeniusOrbits
variable [CharP k p] (ne : ℓ ≠ p) {v : P k (RatFunc k)}

include ne in
theorem standard_step (v : P k (RatFunc k)) :
    ∃ g, step A g v.deg = frX v ∧ IsFrobeniusOverPlace v (step A g v.deg) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have b : B.IsFunField k (RatFunc k) := RatFuncLinearPrimes.isFunField
  have w : IsFunctionFieldCharPrimeToEll ℓ p k (RatFunc k) :=
    ⟨Fact.out,ne,inferInstance,inferInstance,b⟩
  have h := CongruenceComparison.fx w v
  obtain ⟨W,e,t⟩ := h
  obtain ⟨g,r⟩ := A.decompose (m := v.deg)
    (fun z => constants_at b e t _ (Tripod.finite_scalar (p := p) z))
  refine ⟨g,r.symm,?_⟩
  rw [step,← r]
  exact ⟨W,e,t⟩

theorem point_step (q : PointOver v.val m (step A g m)) :
    m = v.deg ∧ IsFrobeniusOverPlace v (step A g m) := by
  obtain ⟨_,_,c,W,e,t⟩ := q
  change below W = v.val at e
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have eq := card_at (v := v) (t := p) RatFuncLinearPrimes.isFunField e
  rw [e] at eq
  refine ⟨Nat.pow_right_injective (show 2 ≤ Nat.card k from Finite.one_lt_card)
    (c.symm.trans eq),W,e,t.stable,fun x hx => ?_⟩
  rw [card_at (v := v) (t := p) RatFuncLinearPrimes.isFunField e,← eq,c]
  exact t.power x hx

include ne in
theorem point_conjugate (good : v.val ∉ Tripod.cuts k)
    (x : IsFrobeniusOverPlace v (step A g v.deg))
    (y : IsFrobeniusOverPlace v (step A h v.deg)) :
    ∃ T : (End (SeriesClosure ℓ) V)ˣ,
      A.transport h v.deg = T * A.transport g v.deg * T⁻¹ := by
  obtain ⟨W,e,t⟩ := x
  obtain ⟨U,f,r⟩ := y
  obtain ⟨a,rfl⟩ := InfinitelyManyPlacesLemmas.conj W U (e.trans f.symm)
  apply inert_conjugate A ne
    (B2.one_le_place_degree inferInstance RatFuncLinearPrimes.isFunField v) a
  have nt : act a W ≠ ⊤ := fun b => v.2.2 (f.symm.trans (b ▸ below_top_eq_top))
  exact ⟨_,⟨nt,fun z => good (f ▸ z)⟩,inertAt_mul_inv_of_frobAt (frobAt_conj₂ a t) r⟩

end Modular

open Lean in
run_cmd do
  for name in [``Modular.standard_step, ``Modular.point_step, ``Modular.point_conjugate] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
