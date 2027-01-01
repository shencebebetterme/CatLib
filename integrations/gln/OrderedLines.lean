/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:36:49 +08:00
-/
import integrations.gln.CleanPlaces
import integrations.gln.GaloisCosets
import integrations.gln.LineDetection

/-! # Forcing finite quotients of the arithmetic group of ordered configurations
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Specialization Arrangement Arrangement.Diagonal
open External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Sphere RootFrame
open Polynomial IsLocalRing RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree
open SpecializationValuationComparison
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {I : Type*} {n p : ℕ} {w : Fin n → I} {k K : Type}
    [Field k] [Finite k] [Field K] [Algebra (AlgebraicClosure k) K] [IsAlgClosed K]
    [Fact p.Prime] [CharP k p] {W : ValuationSubring (Cl (RatFunc k))}
    {M : Detectors.Frame (colorConstants w k) K} {Y : RootFrame (colorExtension w k)}

local notation "𝕜" => AlgebraicClosure k

variable {f : Fin n → k[X]}
    (T : NormalExtension.Specialization (labelChart Y).π (Line.parameter f) (Cl (RatFunc k)))
    {v : Line.Place k} {t : GK (RatFunc k)}

open LocalFactorRoots

include p in
theorem ordered_line (Y : RootFrame (colorExtension w k))
    (size : 3 ≤ n) (big : n < p) (count : n ≤ Nat.card k)
    (large : Nat.card (Option (Edge n)) < Nat.card k)
    (N : OpenNormalSubgroup (labelChart Y).A) :
    ∃ (f : Fin n → k[X])
      (T : NormalExtension.Specialization (labelChart Y).π (Line.parameter f) (Cl (RatFunc k))),
      Diagonal.Line.Clean f ∧ MvPolynomial.aeval f (orderedDivisor w k) ≠ 0 ∧ FullMod N T.map := by
  let X := labelChart Y
  let b := has_ordered (t := p) w count
  let C := X.unramified.classes p
  have d := dense_affine X.unramified X.cont X.onto b
  obtain ⟨r,hr,a,ha⟩ := (C.lists b).nonempty
  obtain ⟨S,u,m,_,mem,force⟩ := PointClasses.force_quotient (L := C.lists b) d N hr ha
  obtain ⟨f,c,nz,all⟩ := Diagonal.Line.clean_points C size big large S u ⟨r,m⟩ mem
  obtain ⟨L⟩ := Line.realization X.cont nz X.unramified
  refine ⟨f,L,c,nz,force L.map ?_⟩
  intro i hi
  obtain ⟨_,P,x,e,z⟩ := all i hi
  obtain ⟨g,_,v⟩ := Line.value L X.unramified _ P x z
  exact ⟨g,e ▸ v⟩

/-- Only the unramified and point-class fields of the pullback are
needed for degrees. Ramification on the full group is treated by
`covered_line`. -/
def ordered_pullback (p : ℕ) [Fact p.Prime] [CharP k p]
    (nz : MvPolynomial.aeval f (orderedDivisor w k) ≠ 0) :
    Line.Pullback ((labelChart Y).unramified.classes p)
      (1 : (labelChart Y).A →* Unit) f nz :=
  Line.ofSpecialization T p nz (labelChart Y).unramified (r := 1) (by intro _ _; rfl)
    one_pos (by simp)

theorem ordered_degrees (nz : MvPolynomial.aeval f (orderedDivisor w k) ≠ 0) :
    Degrees k p ((labelChart Y).d.comp T.map) :=
  (ordered_pullback T p nz).degrees (labelChart Y).continuous_degree
    ((labelConstants Y).classes (labelChart Y).unramified (labelChart Y).degree)

open Lean in
run_cmd do
  for name in [``ordered_line, ``ordered_degrees] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
