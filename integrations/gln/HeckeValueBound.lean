/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:14:50 +08:00
-/
import integrations.gln.HeckeInduction

/-! # Uniformly many first Hecke eigenvalues per degree in positive characteristic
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

variable [Finite k] [Algebra (ZMod ℓ) E]

/-- The set of possible first eigenvalues at each degree for a single
nonzero automorphic eigenfunction. The common bound needs no central
character and no assumption on its constant terms. -/
def heckeValues (N : B.HDiv k K) (φ : Fam k K n → E) (d : ℕ) : Set E :=
  {a | ∃ v : P k K, N v = 0 ∧ v.deg = d ∧ HeckeAt φ v 1 a}

theorem eigenvalue_bound (f : B.IsFunField k K) (q : (Nat.card k : ZMod ℓ) ≠ 0)
    (pos : 0 < n) (h : IsLeftRightInvariantOfLevel ⊤ N φ)
    (nz : ∃ g, IsAdelicFamily g ∧ φ g ≠ 0) : UniformValues (heckeValues N φ) := by
  by_cases e : ∃ v, N v = 0
  swap
  · refine ⟨0,fun d => ⟨∅,le_rfl,?_⟩⟩
    rintro _ ⟨v,hv,_⟩
    exact (e ⟨v,hv⟩).elim
  obtain ⟨v₀,hv₀⟩ := e
  have unif (v : P k K) : ∃ t : Kˣ, B.IsUnif v (t : K) := by
    obtain ⟨t,a⟩ := (base_holds k K f).1 v
    exact ⟨Units.mk0 t (ne_zero_of_isUniformizer a),a⟩
  choose π hπ using unif
  have inv (χ : Dual (ZMod ℓ) E) :
      IsLeftRightInvariantOfLevel ⊤ N (Probe.scalars φ χ) :=
    ⟨h.1,fun g hg γ b u hu => congrArg χ (h.2 g hg γ b u hu)⟩
  obtain ⟨g,hg,a⟩ := nz
  obtain ⟨χ,m⟩ := scalar_nonzero (R := ZMod ℓ) a
  obtain ⟨L,z⟩ := test_rank f q hπ hv₀ pos _ _ inv ⟨χ,g,hg,m⟩
  apply L.eigenvalues z (c := fun _ => 1) fun _ => one_ne_zero
  rintro d b ⟨v,e,t,w⟩
  refine ⟨v,e,t,fun l x hx => ?_⟩
  have r : IntegralCosetSum v (π v) 1 φ x = b * φ x := w _ (hπ v) x hx
  obtain ⟨D,_,c,_,s⟩ := hecke_translates f (hπ v) n 1
  unfold spherical
  rw [one_mul,← r,s,s,map_sum]
  rfl

end Modular

open Lean in
run_cmd do
  for name in [``Modular.eigenvalue_bound] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
