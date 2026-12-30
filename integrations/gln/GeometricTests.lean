/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:52:15 +08:00
-/
import integrations.gln.GeometricCharts

/-! # The paper from geometric comparison and the two towers

The global hypotheses on the arithmetic side are geometric group
maps, the indicated local comparisons and the two towers. Neither
Frobenius classes nor curve pullbacks need to be supplied.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine
open Braids Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open scoped Classical

open External
open Affine.NormalExtension ColoredCoordinates
open ArtinBraid ColoredBraid Sphere


/-- For cofinally many reduction primes realize the comparison with
the prime-to-characteristic braid group on the geometric kernel.
The quotient action is constructed in the proof. -/
def GeometricTests : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ (w : Fin n → I) (r e : ℕ), 0 < r → 0 < e →
    ∃ᶠ t : ℕ in atTop, ∃ (_ : Fact t.Prime) (ι : ℂ ≃+* ℂ_[t]) (L : LocalPair ι)
      (A : (L.model w r).OpenAction e)
      (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k t)
      (P : NormalExtension (Base w k)) (C : Constants P k) (Y : RootFrame P)
      (H : Affine.NormalExtension.Comparison C (divisor w k)
        (frobeniusPower (L.model w r).openAction e)),
        Nat.card k = t^e ∧ HasRoots k P ∧ ∀ h : n ≤ Nat.card k, GeometricChart Y H A h

theorem GeometricTests.colored (h : GeometricTests) : ColoredTests := by
  intro I n hn w r e hr he
  refine ((h hn w r e hr he).and_eventually
    ((eventually_gt_atTop n).and (eventually_gt_atTop r))).mono ?_
  rintro t ⟨⟨ht,ι,L,A,k,f,fin,ch,P,C,Y,H,size,root,T⟩,large,small⟩
  have bound : n < Nat.card k := size.symm ▸ large.trans_le (Nat.le_self_pow he.ne' _)
  obtain ⟨U⟩ := (L.actions w r e).2
  exact ⟨ht,ι,L,A,U,k,f,fin,ch,_,size,fun j => (T j).tests large hr small bound root U⟩

theorem theorem11_of_geometric_tests (arithmetic : GeometricTests) (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  theorem11_of_colored_tests arithmetic.colored three sec inj

open Lean in
run_cmd do
  for name in [``GeometricTests.colored, ``theorem11_of_geometric_tests] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
