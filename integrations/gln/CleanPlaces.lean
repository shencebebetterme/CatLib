/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:35:00 +08:00
-/
import integrations.gln.LineValuations

/-! # The inertia alternatives for polynomial curves in the ordered chart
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
local notation "Z₀" => pointOver T ∘ Y.root
local notation "j₀" => residueConstants (RingHom.comp (pointOver T) (Constants.i (colorConstants w k))) W

include p in
theorem clean_place (size : 3 ≤ n) (good : Diagonal.Line.Clean f)
    (nz : MvPolynomial.aeval f (orderedDivisor w k) ≠ 0)
    (e : below W = v.val) (h : InertAt t W) :
    T.map t = 1 ∨ Diagonal.Line.HasShape (j₀) (Z₀) := by
  have sur := geometric_residue (p := p) e (j₀)
  have inj : Injective (Line.poly k) :=
    (algebraMap (RatFunc k) (Cl (RatFunc k))).injective.comp (IsFractionRing.injective k[X] (RatFunc k))
  rw [label_coordinates]
  obtain ⟨_|a,rfl⟩ := pl_surjective₃ v
  · obtain ⟨r,q⟩ := Diagonal.Line.lift_reduction ((Line.poly k).comp C) (constant_regular W) sur
    let edge : Edge n := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩
    exact Or.inr (Diagonal.Line.pole_shape good edge _ inj r q (degree_drop e))
  obtain ⟨r,q⟩ := Diagonal.Line.lift_reduction (Line.poly k) (Line.poly_mem e) sur
  by_cases m : r (MvPolynomial.aeval f (orderedDivisor w k)) = 0
  · exact Or.inr (Diagonal.Line.finite_shape good nz _ inj r q m)
  left
  apply T.inertia W (Line.regular e) (labelChart Y).unramified _ t h.2
  rw [Line.at_prime T e]
  intro y
  have H : j₀ (r (MvPolynomial.aeval f (orderedDivisor w k))) = 0 :=
    ((q _).value (v := ⟨_,Line.poly_mem e _⟩) rfl).symm.trans y
  exact m ((map_eq_zero _).mp H)


theorem covered_line {hn : (n:𝕜) ≠ 0}
    {q : stabilizer w →* (colorChart w k).tameGroup p}
    (mark : MarkedLevels (M.independent Y) hn (tameDeck M Y p) q)
    (size : 3 ≤ n) (good : Diagonal.Line.Clean f)
    (nz : MvPolynomial.aeval f (orderedDivisor w k) ≠ 0)
    (a : (labelChart Y).B) (eq : T.map t = (labelChart Y).i a)
    (h : t ∈ InertiaOff₂ (∅ : ValuationSubringSet (RatFunc k))) :
    Covered (q '' twists (stabilizer w)) (labelTame Y p a) := by
  obtain ⟨V,m,z⟩ := h
  obtain ⟨v,hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := k) m.1
  rcases clean_place (p := p) T size good nz (v := v) hv.symm z with u|⟨Z,c,d,s,y⟩
  · left
    rw [show a = 1 from (labelChart Y).inclusion.injective
      (eq.symm.trans (u.trans (map_one _).symm)),map_one]
  have : CharP (Cl (RatFunc k)) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc k) _).injective p
  have global : CurveField (RatFunc k) :=
    ⟨k,inferInstance,inferInstance,inferInstance,ratFunc_isFunField k⟩
  exact mark.at_place T global (Line.param_nonzero nz)
    ⟨fun o => v.2.2 (hv.trans o),z.1,z.2⟩ a eq.symm s y

open Lean in
run_cmd do
  for name in [``clean_place, ``covered_line] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
