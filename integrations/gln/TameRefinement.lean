/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:25:12 +08:00
-/
import integrations.gln.TameExponent
import integrations.gln.GeometricSurjection
import integrations.gln.AffineChebotarev

/-! # Witt refinement for tame configuration covers
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open NonPolarizableAndCovers
open External.Companion.Specialization
namespace ComplexPoints
open External External.Companion External.Companion.ColoredCoordinates
open ColoredBraid Sphere Arrangement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {I : Type*} {n p m : ℕ} {w : Fin n → I} {l : Type} [Field l] [Finite l]
    [Fact p.Prime] [CharP l p] (Y : RootFrame (colorExtension w l))

include Y
theorem tame_refinement (pos : 0 < n) (large : n < p) (count : n ≤ Nat.card l)
    (hm : 0 < m) (cop : ¬ p ∣ m) (N : OpenNormalSubgroup ((colorChart w l).tameGroup p))
    (kill : ∀ x ∈ (colorChart w l).loops ⊤,
      Images.project N ((colorChart w l).tameMap p x) ^ m = 1) :
    ∃ q : stabilizer w →* Images.Part N, Surjective q ∧
      (∀ b ∈ twists (stabilizer w), q b ^ m = 1) ∧
      Images.Extends p ((colorChart w l).tameGroup p) (twists (stabilizer w)) m q := by
  obtain ⟨K,_,_,_,⟨M⟩⟩ := Detectors.frame w l
  let k := AlgebraicClosure l
  have : Countable (AlgebraicClosure l) := Set.countable_univ_iff.mp
    ((Algebraic.countable l (AlgebraicClosure l)).mono (fun a _ => Algebra.IsAlgebraic.isAlgebraic a))
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have hn : (n:k) ≠ 0 := fun e => large.not_ge (Nat.le_of_dvd pos
    ((CharP.cast_eq_zero_iff k p _).mp e))
  have ne : (m:K) ≠ 0 := fun e => cop ((CharP.cast_eq_zero_iff K p _).mp e)
  have b := (colorChart w l).tame_bounded (H := Y.perm.ker) N kill
  obtain ⟨T,det⟩ := b.detects
  obtain ⟨y,L,_,_,_,_,d⟩ := M.present Y hn b det hm ne
  obtain ⟨V,h⟩ := TameLine.geometric_line l k p
  have a := Axis.configuration_layer (p := p) d h
  have := M.algebraic Y hn
  obtain ⟨q,s,g,e⟩ := refinement_monodromy (p := p) a (RingEquiv.refl k) Y ne pos large cop d.invariant (M.full Y count)
    d.through (b.onto.comp (M.deck_onto Y)) d.unram
  obtain ⟨j,c,u,_⟩ := (colorChart w l).power_projection Y.exponent (Nat.factorial_pos n) hm
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun h =>
      large.not_ge (((Fact.out : p.Prime).dvd_factorial).mp h)))
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr cop)
  exact ⟨q,s,g,e.pull c u⟩


/-- No fixed exponent on the twists is needed for the comparison on open subgroups. -/
theorem tame_braid_comparison (pos : 0 < n) (large : n < p) (count : n ≤ Nat.card l) :
    ∃ s : completion (stabilizer w) →* (colorChart w l).tameGroup p,
      Continuous s ∧ Surjective s ∧ OnCovers p s := by
  have := stabilizer_fg w
  let T : Images.FiniteTests (stabilizer w) ((colorChart w l).tameGroup p) :=
    ⟨fun _ _ => True,fun _ _ _ => trivial⟩
  have b := affine_point p (divisor_ne_zero w l)
  suffices ∃ s : completion (stabilizer w) →* (colorChart w l).tameGroup p, Continuous s ∧
      Surjective s ∧ OnCovers p s ∧
      ∀ N, T.good N ((Images.project N).comp (s.comp (incl (stabilizer w)))) by
    obtain ⟨s,c,u,o,_⟩ := this
    exact ⟨s,c,u,o⟩
  apply T.of_powers Fact.out (twists (stabilizer w))
  intro N
  obtain ⟨r,h,o,k⟩ := tame_exponent (colorChart w l) b N
  refine ⟨r,h,o,fun m hm d cop => ?_⟩
  obtain ⟨q,s,g,e⟩ := tame_refinement Y pos large count hm cop N fun x hx =>
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (k _ hx)).trans d)
  exact ⟨q,trivial,s,g,e⟩

end ComplexPoints

open Lean in
run_cmd do
  for name in [``ComplexPoints.tame_refinement, ``ComplexPoints.tame_braid_comparison] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
