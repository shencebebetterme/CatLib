/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:08:02 +08:00
-/
import integrations.gln.TameRigidityTransfer
import integrations.gln.FieldComparison

/-! # Transfer of parabolic rigidity using the generic field comparison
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
variable {J k V Q U W : Type} [Field k] [Finite k] [Finite J]
  {D : MvPolynomial J k} [IsIntegrallyClosed (MvPolynomial J k)]
  {C : Constants (generic (MvPolynomial J k)) k}
  {p ℓ m : ℕ} [Fact ℓ.Prime] [Fact m.Prime] [Fact p.Prime] [CharP k p]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl m}
  [Group Q] [Group U] [Group W] [TopologicalSpace Q] [TopologicalSpace U] [TopologicalSpace W]
  [CompactSpace Q] [T2Space Q] [T2Space U] [IsTopologicalGroup U]
  [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W] [IsTopologicalGroup W]
  {i : Q →* U} {j : W →* Q} {E : Set Q}
variable (X : OpenChart C D) {s : X.B →* Q} {t : X.A →* U} {a : X.A}
  {ρ τ : Representation ℂ U V} {G : Type} [Group G] [Group.FG G] {f : G →* Q}
  (b : ∃ n : ℕ+, Nonempty (Point D p n))

theorem full_rigidity_transfer
    (full : X = OpenChart.full C D) (nz : D ≠ 0)
    (hl : ℓ ≠ p) (hm : m ≠ p)
    (F : FrobeniusMap X.i i s t) (onto : Surjective t) (covers : OnCovers p s)
    (tame : (generic (MvPolynomial J k)).TameCurves D p X.π t)
    (deg : X.d a = External.Companion.frobenius)
    (dense : DenseRange f) (cj : Continuous j) (fi : j.range.FiniteIndex)
    (marks : ∀ x ∈ E, Covered (s '' X.loops ⊤) x)
    (detect : ParabolicCurves i j (t '' ((X.unramified.classes p).tests b).forward) E p (Nat.card k) (t a))
    (c : PureSimple i (t '' ((X.unramified.classes p).tests b).forward) κ ρ)
    (d : PureSimple i (t '' ((X.unramified.classes p).tests b).forward) ι τ)
    (poly : ∀ x ∈ t '' ((X.unramified.classes p).tests b).forward, (ρ x).charpoly = (τ x).charpoly)
    (rigid : LocalRigid κ.toRingHom (pull (ρ.linHom ρ) i) E) :
    LocalRigid ι.toRingHom (pull (τ.linHom τ) i) E := by
  refine affine_rigidity_transfer X b hl hm F onto covers tame deg dense cj fi marks ?_
    detect c d poly rigid
  subst X
  have cmp : Geometric.Compares k J κ ι D := fieldComparison k J ℓ m p hl hm κ ι D nz
  intro V' W' _ _ _ _ _ _ σ π cσ dπ
  exact cmp.chart (C := C) hl hm b deg cσ dπ

open Lean in
run_cmd do
  for name in [``full_rigidity_transfer] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
