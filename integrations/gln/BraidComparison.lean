/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:40:31 +08:00
-/
import integrations.gln.FullSystems
import integrations.gln.FieldComparison

/-! # From geometric braid comparison to Frobenius divisibility -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion External.Companion.Affine
open ColoredCoordinates ColoredBraid Sphere Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped Classical

variable {I : Type 1} {n r e ℓ t : ℕ} {w : Fin n → I} {k : Type}
    [Field k] [Finite k] [Fact t.Prime] [CharP k t]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}

attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem Chart.configuration_system {p : ℕ} [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl p}
    (Y : RootFrame (colorExtension w k)) {φ : colorGroup Y r ≃ₜ* colorGroup Y r}
    (Z : (colorChart w k).Action Y.perm.ker r φ) (U : ArithmeticAction φ)
    {G : Type} [Group G] [Group.FG G] {s : G →* colorGroup Y r} (dense : DenseRange s)
    (large : n < t) (hr : 0 < r) (small : r < t) (hp : p ≠ t) (hl : ℓ ≠ t)
    : ∃ X : FrobeniusPoints U.Total, RealizedTests V κ ι U X := by
  have b := affine_point t (divisor_ne_zero w k)
  have m := Nat.mul_pos (Nat.factorial_pos n) hr
  have ne := Line.prime_to_factorial (k := k) large hr small
  have h := Chart.kernel Z U b Y.exponent m hp hl
  refine ⟨_,affine_tests (V := V) (κ := κ) (ι := ι) (D := divisor w k) U b (Z.cont U) (Z.onto U) (Z.orders U Y.exponent)
    m ne hp hl (h.inertia (Z.square U) (Z.exact U)) ?_⟩
  have f : Geometric.Compares k (Coord w) κ ι (divisor w k) :=
    fieldComparison k (Coord w) p ℓ t hp hl κ ι (divisor w k) (divisor_ne_zero w k)
  have size : 1 < Nat.card k := Finite.one_lt_card
  exact h.rigidity_of_bounds (Z.square U) (Z.exact U) dense (Z.onto U) hp hl size (Z.lift U)
    (f.chart hp hl b Z.degree) (Chart.detect Z U b Y.exponent m ne)

/-- Comparison for the geometric power quotient. No Frobenius lift,
cohomology or congruence assumption is part of the comparison. -/
def BraidComparison (t : ℕ) (Y : RootFrame (colorExtension w k)) (r : ℕ) : Prop :=
  ∃ s : geometric (twists (stabilizer w)) r →* colorGroup Y r,
    Continuous s ∧ Function.Surjective s ∧ OnCovers t s

def Comparisons (w : Fin n → I) (r e : ℕ) : Prop :=
  ∃ᶠ t : ℕ in atTop, ∃ (_ : Fact t.Prime) (k : Type) (_ : Field k) (_ : Finite k)
    (_ : CharP k t) (Y : RootFrame (colorExtension w k)),
      Nat.card k = t^e ∧ BraidComparison t Y r

theorem Comparisons.input (hr : 0 < r)
    (h : Comparisons w r (period V (twists (stabilizer w)) r)) :
    RigidInput V ι (twists (stabilizer w)) r := by
  have := stabilizer_fg w
  have many : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  refine many.mono fun p hp => ?_
  have fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨κ⟩ := padic_iso p
  refine ⟨fact,κ,(h.and_eventually ((eventually_gt_atTop n).and ((eventually_gt_atTop r).and
    ((eventually_gt_atTop p).and (eventually_gt_atTop ℓ))))).mono ?_⟩
  rintro t ⟨⟨ht,k,f,fin,ch,Y,size,Q⟩,large,small,x,y⟩
  obtain ⟨s,c,onto,covers⟩ := Q
  obtain ⟨φ,⟨Z⟩⟩ := configuration_action Y r size (period_pos V (twists (stabilizer w)) r)
  have g : Comparison t s := ⟨ht.out,c,onto,covers.retains⟩
  exact ⟨colorGroup Y r,s,φ,ht.out,c,onto,covers,fun U =>
    Chart.configuration_system Y Z U g.dense large hr small x.ne y.ne⟩

def BraidComparisons : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ (w : Fin n → I) (r e : ℕ),
    0 < r → 0 < e → Comparisons w r e

theorem BraidComparisons.periodic (h : BraidComparisons) : PeriodicRigid := by
  intro I n hn w V _ _ _ ρ d test r hr adm words F v hv ℓ prime m ι a
  exact (h hn w r _ hr (period_pos V (twists (stabilizer w)) r)).input hr

theorem BraidComparisons.integrality (h : BraidComparisons) : ConfigurationIntegrality :=
  configuration_of_rigid h.periodic

theorem theorem11_of_braid_comparisons (arithmetic : BraidComparisons)
    (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  Palcoux.theorem11_standard_of_remaining (Sphere.PeriodicRigid.localBounds arithmetic.periodic) three sec inj


open Lean in
run_cmd do
  for name in [``affine_companion, ``affine_tests, ``Chart.configuration_system,
      ``Comparisons.input, ``BraidComparisons.integrality, ``theorem11_of_braid_comparisons] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
