/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:57:31 +08:00
-/
import integrations.gln.SeriesPlace

/-! # A place preserving reduction on the algebraic numbers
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

open IsLocalRing Cardinal
/-- Agreement on algebraic numbers. Transcendental elements need not
have the same valuation, even when they are close to zero. -/
def Compatible (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)) : Prop :=
  ∀ x : PadicAlgCl ℓ, IsAlgebraic ℚ x → ‖x‖ ≤ 1 →
    x ∈ s.O ∧ (s.val x = 0 ↔ ‖x‖ < 1)

theorem compatible_place (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ), Place s ∧ Compatible s := by
  let L := PadicAlgCl ℓ
  let v := NormedField.valuation (K := L)
  let B := v.valuationSubring
  let D := algebraicClosure ℚ L
  let R : Subring L := D.toSubalgebra.toSubring ⊓ B.toSubring
  have c : #R ≤ ℵ₀ := by
    change #(R : Set L) ≤ ℵ₀
    rw [Cardinal.le_aleph0_iff_set_countable]
    exact (Algebraic.countable ℚ L).mono fun _ a => mem_algebraicClosure_iff.mp a.1
  have char : CharP (ResidueField B) ℓ := by
    refine (CharP.charP_iff_prime_eq_zero (Fact.out : ℓ.Prime)).mpr ?_
    rw [← map_natCast (residue B),residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff L v]
    rw [show (↑(ℓ : B) : L) = ℓ from map_natCast B.toSubring.subtype ℓ]
    exact padic_small ℓ
  let f : R →+* ResidueField B := (residue B).comp (Subring.inclusion
    (show R ≤ B.toSubring from inf_le_right))
  obtain ⟨e⟩ := padic_iso ℓ
  obtain ⟨s,P,h,t⟩ := place_over (ℓ := ℓ) R f c
    ((mk_congr e.symm.toEquiv).trans mk_complex)
  refine ⟨s,P,fun x a b => ?_⟩
  let y : R := ⟨x,mem_algebraicClosure_iff.mpr a,b⟩
  refine ⟨h y.2,(t y).trans ?_⟩
  dsimp only [f,RingHom.comp_apply]
  rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff L v]
  rfl

end Modular

open Lean in
run_cmd do
  for name in [``Modular.compatible_place] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
