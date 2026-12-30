/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:29:52 +08:00
-/
import CatLib.FusionCategory.Frobenius.OrderedPoints
import CatLib.FusionCategory.Frobenius.AffineComparison
import CatLib.FusionCategory.Frobenius.CollisionLine
import CatLib.FusionCategory.Frobenius.CollisionInertia
import CatLib.FusionCategory.Frobenius.KummerDescent
import CatLib.FusionCategory.Frobenius.GeometricInertia
import CatLib.FusionCategory.Frobenius.ProcyclicTest
import Lean.Util.CollectAxioms

/-! Regression checks for the ordered and colored arithmetic groups. -/

open CatLib.Frobenius.External.Companion ColoredCoordinates Affine.NormalExtension
open scoped Classical

variable {I : Type 1} {n : ℕ} (w : Fin n → I) {k : Type} [Field k] [Finite k]

example (k : Type) [Field k] : Nonempty (RootFrame (generic (Base w k))) := frame_exists _ _

/-- A permutation within a color already lifts to degree zero. -/
example (hn : n ≤ Nat.card k) (σ : Equiv.Perm (Fin n)) (hs : w ∘ σ = w)
    (Y : RootFrame (generic (Base w k))) :
    let H := constants (algebraMap k (Base w k))
    ∃ g : H.degree.ker, Y.perm g.val = σ :=
  Y.geometric_permutation _ hn σ hs

/-- Membership in the ordered chart is independent of coloring. -/
example {I' : Type} (w' : Fin n → I') (z : Fin n → k) :
    MvPolynomial.aeval z (RootFrame.orderedDivisor w k) ≠ 0 ↔
      MvPolynomial.aeval z (RootFrame.orderedDivisor w' k) ≠ 0 := by
  rw [RootFrame.distinct_ordered,RootFrame.distinct_ordered]

example {t : ℕ} [Fact t.Prime] [CharP k t] (hn : n ≤ Nat.card k)
    (Y : RootFrame (generic (Base w k))) :
    ∃ j : Y.extension.Fundamental (RootFrame.orderedDivisor w k) →*
      (generic (Base w k)).Fundamental (divisor w k), Continuous j ∧ IsOpenMap j ∧
      Function.Injective j ∧
      j ⁻¹' ((((generic (Base w k)).unramified _).classes t).tests (has_point w hn)).forward =
        (((Y.extension.unramified _).classes t).tests (RootFrame.has_ordered w hn)).forward :=
  Y.canonical_preimage _ _

example (h : n < Nat.card k) (s : Set (Fin n)) :
    ∃ u : Slopes n k, MvPolynomial.aeval (u.curve s w) (divisor w k) ≠ 0 ∧
      ∀ i j, i ∈ s → j ∈ s → i ≠ j → ∃ c : k, c ≠ 0 ∧
        u.line s i - u.line s j = Polynomial.C c * Polynomial.X := by
  obtain ⟨u⟩ := slopes h
  exact ⟨u,u.good _ _,fun i j hi hj ne =>
    ⟨_,sub_ne_zero.mpr (u.injective.ne ne),u.difference s hi hj⟩⟩

open Lean in
run_cmd do
  for name in [``frame_exists, ``RootFrame.perm_surjective, ``RootFrame.independent,
      ``RootFrame.lift_tuple, ``Affine.kernel_invariants, ``RootFrame.invariant,
      ``RootFrame.extension, ``RootFrame.inclusion, ``RootFrame.geometric_permutation,
      ``RootFrame.ordered_power, ``RootFrame.preimage_degree, ``RootFrame.canonical_preimage,
      ``Affine.NormalExtension.Comparison.arithmetic, ``Affine.NormalExtension.Comparison.unramified,
      ``Affine.NormalExtension.Comparison.onto,
      ``Specialization.conjugate, ``RootFrame.isOpen_subgroup, ``RootFrame.restricted_forward,
      ``OrderedInertia.orders, ``OrderedInertia.factor, ``generic_root, ``Constants.fixed_at,
      ``Affine.hasRoots, ``Affine.GeometricKernel.kummer, ``Affine.GeometricKernel.arithmetic_labels,
      ``compact_lifts, ``lift_inertia, ``procyclic_test, ``Slopes.good, ``Slopes.lift] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
