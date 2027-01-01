/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:26:15 +08:00
-/
import integrations.gln.FullRigidityTransfer
import integrations.gln.AffineTameness
import integrations.gln.TameExponent
import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedIntegrality

/-! # Compatibility on the arithmetic tame quotient
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Affine Affine.NormalExtension adicCocycles
variable {J k V : Type} [Field k] [Finite k] [Finite J]
  {D : MvPolynomial J k} [IsIntegrallyClosed (MvPolynomial J k)]
  {C : Constants (generic (MvPolynomial J k)) k}
  {p ℓ m r : ℕ} [Fact ℓ.Prime] [Fact m.Prime] [Fact p.Prime] [CharP k p]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl m}
  (X : OpenChart C D)
  (b : ∃ n : ℕ+, Nonempty (Point D p n))

theorem full_tame_companion (full : X = OpenChart.full C D) (hl : ℓ ≠ p) (hm : m ≠ p)
    {ρ : Representation ℂ X.A V}
    (wild : (generic (MvPolynomial J k)).TameCurves D p X.π ρ.asGroupHom)
    (ι : ℂ ≃+* PadicAlgCl m) (ct : PlaceContinuous κ.toRingHom ρ)
    (ir : ρ.IsIrreducible) (det : determinantFinite ρ) :
    (∀ z ∈ ((X.unramified.classes p).tests b).forward, PureAt ρ z) ∧
      ∃ τ : Representation ℂ X.A V, PlaceContinuous ι.toRingHom τ ∧ τ.IsIrreducible ∧
        determinantFinite τ ∧ (generic (MvPolynomial J k)).TameCurves D p X.π τ.asGroupHom ∧
        (∀ z ∈ (generic (MvPolynomial J k)).curveInertia D,
          IsNilpotent (ρ (X.π z) - 1) ↔ IsNilpotent (τ (X.π z) - 1)) ∧
        ∀ z ∈ ((X.unramified.classes p).tests b).forward, (ρ z).charpoly = (τ z).charpoly := by
  subst X
  obtain ⟨vals,t⟩ := affine_tame_companion (ρ := ρ) b wild hl hm ι ct ir det
  exact ⟨fun z hz => (vals z hz).1.pureAt,t⟩

open Lean in
run_cmd do
  for name in [``full_tame_companion] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
