/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 06:50:20 +08:00
-/
import integrations.gln.GenericBounds
import integrations.gln.CurveBounds
import integrations.gln.CurveQuotients

/-! # Reducing the arithmetic input to two geometric constructions

The field comparison is stated for plain polynomial rings and an
arbitrary nonempty principal open. It is independent of both the
braid comparison and the tower used to solve congruences.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion External.Companion.Affine
open ColoredCoordinates ColoredBraid Sphere Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical

variable {I : Type 1} {n r e ℓ t : ℕ} {w : Fin n → I} {k : Type}
    [Field k] [Finite k] [Fact t.Prime] [CharP k t]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}

attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

def FieldComparison : Prop :=
  ∀ (k J : Type) [Field k] [Finite k] [Finite J] (p ℓ t : ℕ)
    [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime] [CharP k t],
    p ≠ t → ℓ ≠ t → ∀ (κ : ℂ ≃+* PadicAlgCl p) (ι : ℂ ≃+* PadicAlgCl ℓ)
      (d : MvPolynomial J k), d ≠ 0 → Geometric.Compares k J κ ι d

theorem Chart.field_system {p : ℕ} [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl p}
    (Y : RootFrame (colorExtension w k)) {φ : colorGroup Y r ≃ₜ* colorGroup Y r}
    (Z : (colorChart w k).Action Y.perm.ker r φ) (U : ArithmeticAction φ)
    {G : Type} [Group G] [Group.FG G] {s : G →* colorGroup Y r} (dense : DenseRange s)
    (large : n < t) (hr : 0 < r) (small : r < t) (hp : p ≠ t) (hl : ℓ ≠ t)
    {h : n ≤ Nat.card k} (o : Chart.OrderedCongruences Y r t p ℓ h)
    (comp : FieldComparison) :
    ∃ X : FrobeniusPoints U.Total, RealizedTests V κ ι U X := by
  have b := has_point w (t := t) h
  have m := Nat.mul_pos (Nat.factorial_pos n) hr
  have ne := Line.prime_to_factorial (k := k) large hr small
  have tr := Chart.congruences (C := colorConstants w k) Y Z U o
  have u := Chart.construction Z U b Y.exponent m ne hp hl tr
  refine ⟨_,u.realized (V := V) (κ := κ) (ι := ι) dense ?_⟩
  have f : Geometric.Compares k (Coord w) κ ι (divisor w k) := comp k (Coord w) p ℓ t hp hl κ ι (divisor w k) (divisor_ne_zero w k)
  have size : 1 < Nat.card k := Finite.one_lt_card
  exact (Chart.kernel Z U b Y.exponent m hp hl).rigidity_of_bounds (Z.square U)
    (Z.exact U) dense (Z.onto U) hp hl size (Z.lift U)
    (f.chart hp hl b Z.degree) (Chart.detect Z U b Y.exponent m ne)

structure TameChart (Y : RootFrame (colorExtension w k))
    (r t : ℕ) [Fact t.Prime] [CharP k t] (h : n ≤ Nat.card k) : Prop where
  compare : ∃ s : geometric (twists (stabilizer w)) r →* colorGroup Y r,
    Continuous s ∧ Function.Surjective s ∧ OnCovers t s
  congruences : ∀ p ℓ : ℕ, p.Prime → ℓ.Prime → p ≠ t → ℓ ≠ t →
    Chart.OrderedCongruences Y r t p ℓ h

def TameCharts (w : Fin n → I) (r e : ℕ) : Prop :=
  ∃ᶠ t : ℕ in atTop, ∃ (_ : Fact t.Prime) (k : Type) (_ : Field k) (_ : Finite k)
    (_ : CharP k t) (Y : RootFrame (colorExtension w k)) (h : n ≤ Nat.card k),
      Nat.card k = t^e ∧ TameChart Y r t h

theorem TameCharts.input (comp : FieldComparison) (hr : 0 < r)
    (h : TameCharts w r (period V (twists (stabilizer w)) r)) :
    RigidInput V ι (twists (stabilizer w)) r := by
  have := stabilizer_fg w
  have many : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  refine many.mono fun p hp => ?_
  have fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨κ⟩ := padic_iso p
  refine ⟨fact,κ,(h.and_eventually ((eventually_gt_atTop n).and ((eventually_gt_atTop r).and
    ((eventually_gt_atTop p).and (eventually_gt_atTop ℓ))))).mono ?_⟩
  rintro t ⟨⟨ht,k,f,fin,ch,Y,hn,size,Q⟩,large,small,x,y⟩
  obtain ⟨s,c,onto,covers⟩ := Q.compare
  obtain ⟨φ,⟨Z⟩⟩ := configuration_action Y r size (period_pos V (twists (stabilizer w)) r)
  have g : Comparison t s := ⟨ht.out,c,onto,covers.retains⟩
  exact ⟨colorGroup Y r,s,φ,ht.out,c,onto,covers,fun U =>
    Chart.field_system Y Z U g.dense large hr small x.ne y.ne
      (Q.congruences p ℓ hp Fact.out x.ne y.ne) comp⟩

def TameConfigurations : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ (w : Fin n → I) (r e : ℕ),
    0 < r → 0 < e → TameCharts w r e

theorem TameConfigurations.periodic (comp : FieldComparison) (h : TameConfigurations) : PeriodicRigid := by
  intro I n hn w V _ _ _ ρ d test r hr adm words F v hv ℓ prime m ι a
  exact (h hn w r _ hr (period_pos V (twists (stabilizer w)) r)).input comp hr

theorem theorem11_of_tame_charts (comp : FieldComparison) (arithmetic : TameConfigurations)
    (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  Palcoux.theorem11_standard_of_remaining (Sphere.PeriodicRigid.localBounds (arithmetic.periodic comp)) three sec inj

open Lean in
run_cmd do
  for name in [``Geometric.generates, ``Geometric.below_iff, ``Geometric.Compares.chart,
      ``CurveKernel.rigidity_of_bounds, ``Chart.field_system, ``theorem11_of_tame_charts] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
