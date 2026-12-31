/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:57:13 +08:00
-/
import integrations.gln.RefinementMonodromy
import integrations.gln.LineModels
import Mathlib.Algebra.AlgebraicCard
import CatLib.FusionCategory.Frobenius.ConfigurationLifting
import CatLib.FusionCategory.Frobenius.SummandModel

/-! # Specializing the colored braid group onto the geometric configuration quotient -/

noncomputable section
open Function Set NonPolarizableAndCovers
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.ComplexPoints
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

open External External.Companion External.Companion.ColoredCoordinates
open ColoredBraid Sphere Arrangement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {I : Type*} {n p m : ℕ} {w : Fin n → I} {l : Type} [Field l] [Finite l]
    [Fact p.Prime] [CharP l p] (Y : RootFrame (colorExtension w l))

theorem extensible_braid_image (pos : 0 < n) (large : n < p) (count : n ≤ Nat.card l)
    (hm : 0 < m) (cop : ¬ p ∣ m) (N : OpenNormalSubgroup (colorGroup Y m)) :
    ∃ q : stabilizer w →* Images.Part N, Surjective q ∧
      (∀ b ∈ twists (stabilizer w), q b ^ m = 1) ∧
      Images.Extends p (colorGroup Y m) (twists (stabilizer w)) m q := by
  obtain ⟨K,_,_,_,⟨M⟩⟩ := Detectors.frame w l
  let k := AlgebraicClosure l
  have : Countable (AlgebraicClosure l) := Set.countable_univ_iff.mp
    ((Algebraic.countable l (AlgebraicClosure l)).mono (fun a _ => Algebra.IsAlgebraic.isAlgebraic a))
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have hn : (n:k) ≠ 0 := fun e => large.not_ge (Nat.le_of_dvd pos
    ((CharP.cast_eq_zero_iff k p _).mp e))
  have ne : (m:K) ≠ 0 := fun e => cop ((CharP.cast_eq_zero_iff K p _).mp e)
  have b := Detectors.bounded (colorChart w l) (H := Y.perm.ker) (m := m) N
  obtain ⟨T,det⟩ := b.detects
  obtain ⟨y,L,_,_,_,_,d⟩ := M.present Y hn b det hm ne
  obtain ⟨V,h⟩ := TameLine.geometric_line l k p
  have a := Axis.configuration_layer (p := p) d h
  have := M.algebraic Y hn
  exact refinement_monodromy (p := p) a (RingEquiv.refl k) Y ne pos large cop d.invariant (M.full Y count)
    d.through (b.onto.comp (M.deck_onto Y)) d.unram

theorem finite_braid_image (pos : 0 < n) (large : n < p) (count : n ≤ Nat.card l)
    (hm : 0 < m) (cop : ¬ p ∣ m) (N : OpenNormalSubgroup (colorGroup Y m)) :
    ∃ q : stabilizer w →* Images.Part N, Surjective q ∧
      ∀ b ∈ twists (stabilizer w), q b ^ m = 1 := by
  obtain ⟨q,s,h,_⟩ := extensible_braid_image Y pos large count hm cop N
  exact ⟨q,s,h⟩

/-- Specialization respects the power relations and detects prime-to-p
quotients on every open subgroup containing the kernel. -/
theorem geometric_on_covers (pos : 0 < n) (large : n < p) (count : n ≤ Nat.card l)
    (hm : 0 < m) (cop : ¬ p ∣ m) :
    ∃ s : geometric (twists (stabilizer w)) m →* colorGroup Y m, Continuous s ∧ Surjective s ∧
      OnCovers p s := by
  have := stabilizer_fg w
  exact Images.power_covers (Fact.out : p.Prime) _ _ (extensible_braid_image Y pos large count hm cop)

theorem geometric_surjection (pos : 0 < n) (large : n < p) (count : n ≤ Nat.card l)
    (hm : 0 < m) (cop : ¬ p ∣ m) :
    ∃ s : geometric (twists (stabilizer w)) m →* colorGroup Y m, Continuous s ∧ Surjective s := by
  obtain ⟨s,c,o,_⟩ := geometric_on_covers Y pos large count hm cop
  exact ⟨s,c,o⟩

open Lean in
run_cmd do
  for name in [``Axis.configuration_layer, ``extensible_braid_image, ``finite_braid_image,
      ``geometric_on_covers, ``geometric_surjection] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
