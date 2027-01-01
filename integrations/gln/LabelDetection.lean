/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:37:17 +08:00
-/
import integrations.gln.OrderedLines

/-! # The geometric image and Frobenius classes of the detecting lines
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

theorem ordered_frobenius (count : n ≤ Nat.card k)
    (b : ∃ d : ℕ+, Nonempty (Affine.Point (divisor w k) p d))
    (nz : MvPolynomial.aeval f (orderedDivisor w k) ≠ 0)
    (hw : IsPlaceOff (B2.sS (Line.cut nz)) W) (fr : FrobAt t W) :
    ∃ x ∈ (((colorChart w k).unramified.classes p).tests b).forward,
      IsConj (forgetLabels Y (T.map t))⁻¹ x := by
  let X := colorChart w k
  let B := has_ordered (t := p) w count
  let C := (labelChart Y).unramified.classes p
  obtain ⟨d,x,e⟩ := (ordered_pullback T p nz).frobenius_point hw fr
  have m : C.frob d x ∈ (C.tests B).forward :=
    (C.tests B).mem d.val d.pos _ (C.represents B x)
  have sub : forgetLabels Y ⁻¹' ((X.unramified.classes p).tests b).forward =
      (C.tests B).forward :=
    Y.restricted_forward X.unramified X.onto (forget_kernel Y) b B
  rw [← sub] at m
  refine ⟨_,m,?_⟩
  rw [← map_inv]
  exact (forgetLabels Y).map_isConj e

theorem ordered_detection (Y : RootFrame (colorExtension w k))
    (size : 3 ≤ n) (big : n < p) (count : n ≤ Nat.card k)
    (large : Nat.card (Option (Edge n)) < Nat.card k)
    (a : GK (RatFunc k)) (pow : ∀ x ∈ kSet (K := RatFunc k) p, a x = x ^ Nat.card k)
    (N : OpenNormalSubgroup (labelChart Y).B) :
    ∃ (f : Fin n → k[X])
      (T : NormalExtension.Specialization (labelChart Y).π (Line.parameter f) (Cl (RatFunc k)))
      (s : GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK (RatFunc k))) →* (labelChart Y).B),
      Diagonal.Line.Clean f ∧ MvPolynomial.aeval f (orderedDivisor w k) ≠ 0 ∧
      Continuous s ∧ (∀ g, T.map g.val = (labelChart Y).i (s g)) ∧ FullMod N s := by
  let X := labelChart Y
  obtain ⟨P,hit⟩ := kernel_cosets X.inclusion X.d X.continuous_degree X.exact_degree
    (ratFunc_isFunField k) a pow N
  obtain ⟨f,T,c,nz,full⟩ := ordered_line Y size big count large P
  obtain ⟨s,h⟩ := hit T.map T.cont (ordered_degrees T nz) full
  exact ⟨f,T,s,c,nz,h⟩

open Lean in
run_cmd do
  for name in [``ordered_frobenius, ``ordered_detection] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
