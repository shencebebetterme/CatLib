/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:01:33 +08:00
-/
import integrations.gln.MarkedMonodromy
import integrations.gln.TameRefinement
import CatLib.FusionCategory.Frobenius.MarkedInertia.TameDeck

/-! # Marked comparison in the tame group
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
open ColoredBraid Sphere Arrangement Arrangement.Diagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {I : Type*} {n p m : ℕ} {w : Fin n → I} {l : Type} [Field l] [Finite l]
    [Fact p.Prime] [CharP l p] (Y : RootFrame (colorExtension w l))

variable {K : Type} [Field K] [Algebra (AlgebraicClosure l) K] [IsAlgClosed K]
    (M : Detectors.Frame (colorConstants w l) K) (hn : (n : AlgebraicClosure l) ≠ 0)

include Y M hn
theorem marked_tame_refinement (pos : 0 < n) (large : n < p) (count : n ≤ Nat.card l)
    (hm : 0 < m) (cop : ¬ p ∣ m) (N : OpenNormalSubgroup ((colorChart w l).tameGroup p))
    (kill : ∀ x ∈ (colorChart w l).loops ⊤,
      Images.project N ((colorChart w l).tameMap p x) ^ m = 1) :
    ∃ q : stabilizer w →* Images.Part N, RealizedAt (M.independent Y) hn
      ((Images.project N).comp (tameDeck M Y p)) q ∧ Surjective q ∧
      (∀ b ∈ twists (stabilizer w), q b ^ m = 1) ∧
      Images.Extends p ((colorChart w l).tameGroup p) (twists (stabilizer w)) m q := by
  let k := AlgebraicClosure l
  have : Countable (AlgebraicClosure l) := Set.countable_univ_iff.mp
    ((Algebraic.countable l (AlgebraicClosure l)).mono (fun a _ => Algebra.IsAlgebraic.isAlgebraic a))
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have ne : (m:K) ≠ 0 := fun e => cop ((CharP.cast_eq_zero_iff K p _).mp e)
  have b := (colorChart w l).tame_bounded (H := Y.perm.ker) N kill
  obtain ⟨T,det⟩ := b.detects
  obtain ⟨y,L,a₀,t₀,f₀,g₀,d⟩ := M.present Y hn b det hm ne
  obtain ⟨V,h⟩ := TameLine.geometric_line l k p
  have a := Axis.configuration_layer (p := p) d h
  have := M.algebraic Y hn
  obtain ⟨q,r,s,g,e⟩ := marked_monodromy (p := p) a (RingEquiv.refl k) Y ne pos large cop d.invariant (M.full Y count)
    d.through (b.onto.comp (M.deck_onto Y)) d.unram
  obtain ⟨j,c,u,_⟩ := (colorChart w l).power_projection Y.exponent (Nat.factorial_pos n) hm
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun h =>
      large.not_ge (((Fact.out : p.Prime).dvd_factorial).mp h)))
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr cop)
  exact ⟨q,⟨m,L,a₀,t₀,f₀,g₀,y,a,ne,d.through,r⟩,s,g,e.pull c u⟩


/-- No fixed exponent on the twists is needed for the comparison on open subgroups. -/
theorem marked_tame_braid (pos : 0 < n) (large : n < p) (count : n ≤ Nat.card l) :
    ∃ s : completion (stabilizer w) →* (colorChart w l).tameGroup p,
      Continuous s ∧ Surjective s ∧ OnCovers p s ∧
      ∀ N, RealizedAt (M.independent Y) hn ((Images.project N).comp (tameDeck M Y p))
        ((Images.project N).comp (s.comp (incl (stabilizer w)))) := by
  have := stabilizer_fg w
  let T := finiteMarks (M.independent Y) hn (tameDeck M Y p)
  have b := affine_point p (divisor_ne_zero w l)
  apply T.of_powers Fact.out (twists (stabilizer w))
  intro N
  obtain ⟨r,h,o,k⟩ := tame_exponent (colorChart w l) b N
  refine ⟨r,h,o,fun m hm d cop => ?_⟩
  obtain ⟨q,u,s,g,e⟩ := marked_tame_refinement Y M hn pos large count hm cop N fun x hx =>
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (k _ hx)).trans d)
  exact ⟨q,u,s,g,e⟩

end ComplexPoints

open Lean in
run_cmd do
  for name in [``ComplexPoints.marked_tame_refinement, ``ComplexPoints.marked_tame_braid] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
