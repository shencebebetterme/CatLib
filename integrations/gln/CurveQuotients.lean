/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:56:33 +08:00
-/
import integrations.gln.OrderedSystems
import integrations.gln.Fibrations
import CatLib.FusionCategory.Frobenius.ConfigurationAction

/-! # Frobenius divisibility using the quotient by powers on curves

Use the full arithmetic group of the open before imposing relations.
Only the geometric power quotient needs comparison with braids. There
are no local comparison, characteristic-zero action or equivariance
hypotheses. Prime Frobenius is constructed on the chart itself.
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

/-- The three geometric requirements are independent of coefficient
choices for the local systems. -/
structure CurveQuotient (Y : RootFrame (colorExtension w k))
    (r t : ℕ) [Fact t.Prime] [CharP k t] (h : n ≤ Nat.card k) : Prop where
  compare : ∃ s : geometric (twists (stabilizer w)) r →* colorGroup Y r,
    Continuous s ∧ Function.Surjective s ∧ OnCovers t s
  congruences : ∀ p ℓ : ℕ, p.Prime → ℓ.Prime → p ≠ t → ℓ ≠ t →
    Chart.OrderedCongruences Y r t p ℓ h
  cohomology : Chart.Vertical (colorChart w k) (has_point w (t := t) h)

def CurveQuotients (w : Fin n → I) (r e : ℕ) : Prop :=
  ∃ᶠ t : ℕ in atTop, ∃ (_ : Fact t.Prime) (k : Type) (_ : Field k) (_ : Finite k)
    (_ : CharP k t) (Y : RootFrame (colorExtension w k)) (h : n ≤ Nat.card k),
      Nat.card k = t^e ∧ CurveQuotient Y r t h

theorem CurveQuotients.input (hr : 0 < r)
    (h : CurveQuotients w r (period V (twists (stabilizer w)) r)) :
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
    Chart.ordered_system (C := colorConstants w k) Y Z U g.dense large hr small x.ne y.ne
      (Q.congruences p ℓ hp Fact.out x.ne y.ne) Q.cohomology⟩

def ConfigurationQuotients : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ (w : Fin n → I) (r e : ℕ),
    0 < r → 0 < e → CurveQuotients w r e

theorem ConfigurationQuotients.periodic (h : ConfigurationQuotients) : PeriodicRigid := by
  intro I n hn w V _ _ _ ρ d test r hr adm words F v hv ℓ prime m ι a
  exact (h hn w r _ hr (period_pos V (twists (stabilizer w)) r)).input hr

theorem theorem11_of_curve_quotients (arithmetic : ConfigurationQuotients)
    (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  Palcoux.theorem11_standard_of_remaining (Sphere.PeriodicRigid.localBounds arithmetic.periodic) three sec inj

open Lean in
run_cmd do
  for name in [``configuration_action, ``CurveQuotients.input, ``ConfigurationQuotients.periodic,
      ``theorem11_of_curve_quotients] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
