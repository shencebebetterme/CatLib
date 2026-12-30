/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:46:55 +08:00
-/
import integrations.gln.ChartSystems
import integrations.gln.CollisionBranches
import CatLib.FusionCategory.Frobenius.OrderedCurves

/-! # Ordered congruences and colored cohomology

There is just one congruence tower to construct on the ordered cover.
Its target is the quotient defined by r-th powers along curves. The
cohomology argument remains on the colored group.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine Affine.NormalExtension Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open scoped Classical
namespace Chart
open ColoredCoordinates
open ColoredCoordinates.RootFrame

variable {I : Type*} {n r t p ℓ : ℕ} {w : Fin n → I} {k : Type}
    [Field k] [Finite k] [Fact t.Prime] [CharP k t]
    {P : NormalExtension (Base w k)} {C : NormalExtension.Constants P k}
    (Y : RootFrame P)

def OrderedCongruences (Y : RootFrame P) (r t p ℓ : ℕ) [Fact t.Prime] [CharP k t]
    (h : n ≤ Nat.card k) : Prop :=
  TangentialTower (P := Y.extension.fullGroup (orderedDivisor w k)) p ℓ
    (Y.extension.projection _ r)
    ((((Y.extension.unramified _).classes t).tests (has_ordered w h)).forward)

abbrev chart (C : NormalExtension.Constants P k) := OpenChart.full C (divisor w k)

abbrev group (C : NormalExtension.Constants P k) (Y : RootFrame P) (r : ℕ) :=
  (chart C).quotient Y.perm.ker r

variable {φ : group C Y r ≃ₜ* group C Y r}
    (Z : (chart C).Action Y.perm.ker r φ) (U : ArithmeticAction φ)
    {h : n ≤ Nat.card k}

theorem congruences (o : OrderedCongruences Y r t p ℓ h) :
    TangentialTower (P := (chart C).A) p ℓ (Z.j U)
      ((((chart C).unramified.classes t).tests (has_point w h)).forward) := by
  obtain ⟨f,c,op,inj,sq,lab⟩ := Y.inclusion
  obtain ⟨g,_,eq⟩ := Y.ordered_factor Z U c sq
  apply TangentialTower.cover (P := (chart C).A) (Q := Y.extension.fullGroup (orderedDivisor w k)) f c op
  erw [Y.preimage (P.unramified _) (Y.extension.unramified _) (P.surjective_project _)
    (Y.extension.surjective_project _) inj sq (fun z => (lab z).mp) (has_point w h)
    (has_ordered w h),← eq]
  exact TangentialTower.post o g

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [Group.FG G] [Fact p.Prime] [Fact ℓ.Prime]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}

include Z in
theorem ordered_system {s : G →* group C Y r} (dense : DenseRange s)
    (large : n < t) (hr : 0 < r) (small : r < t) (hp : p ≠ t) (hl : ℓ ≠ t)
    (o : OrderedCongruences Y r t p ℓ h)
    (v : Vertical (chart C) (has_point w (t := t) h)) :
    ∃ X : FrobeniusPoints U.Total, RealizedTests V κ ι U X :=
  ⟨_,realized Z U _ Y.exponent (Nat.mul_pos (Nat.factorial_pos n) hr)
    (Line.prime_to_factorial large hr small) hp hl dense (congruences Y Z U o) v⟩

end Chart

open Lean in
run_cmd do
  for name in [``Chart.congruences, ``Chart.ordered_system] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
