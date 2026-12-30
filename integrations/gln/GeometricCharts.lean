/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:51:23 +08:00
-/
import integrations.gln.CollisionBranches
import integrations.gln.ColoredTests
import CatLib.FusionCategory.Frobenius.ConfigurationTwists

/-! # From a geometric comparison to chart tests

The normalization supplies the Frobenius classes, their degrees
and the polynomial maps. Ramification and the branch condition come
from ordered inertia and local containment. The congruence tower
can be built entirely on the ordered chart.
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

variable {I : Type*} {n r e t : ℕ} {w : Fin n → I} {k : Type}
  [Field k] [Finite k] {P : NormalExtension (Base w k)}
  {C : Constants P k} {Y : RootFrame P}
  {M : MarkedFrobenius (twists (stabilizer w)) r t}
  {H : Affine.NormalExtension.Comparison C (divisor w k) (frobeniusPower M.openAction e)}
  {A : M.OpenAction e} {U : M.QuotientAction e}
  {m : primeCompletion (stabilizer w) t}

variable [Fact t.Prime] [CharP k t]

def representatives (w : Fin n → I) : Set (stabilizer w) :=
  (finite_twist_classes w).choose

theorem representatives_finite (w : Fin n → I) : (representatives w).Finite :=
  (finite_twist_classes w).choose_spec.1

omit [Fact t.Prime] in
theorem represented (b : stabilizer w) (h : b ∈ twists (stabilizer w)) :
    ∃ d ∈ representatives w, IsConj (mark _ t d) (mark _ t b) := by
  obtain ⟨d,m,g,rfl⟩ := (finite_twist_classes w).choose_spec.2.2 b h
  exact ⟨d,m,isConj_iff.mpr ⟨mark _ t g,by rw [map_mul,map_mul,map_inv]⟩⟩

def OrderedTower (Y : RootFrame P)
    (H : Affine.NormalExtension.Comparison C (divisor w k) (frobeniusPower M.openAction e))
    (A : M.OpenAction e) (hn : n ≤ Nat.card k) : Prop :=
  letI := Y.compact_subgroup (H.continuous_arithmetic A)
  ∀ (U : M.QuotientAction e) (p ℓ : ℕ), p.Prime → ℓ.Prime → p ≠ t → ℓ ≠ t →
    TangentialTower (P := ProfiniteGrp.of (Y.subgroup (H.arithmetic A))) p ℓ
      ((M.push A U).comp (Y.subgroup (H.arithmetic A)).subtype)
      ((((Y.restricted_unramified (H.unramified A)).classes t).tests
        (RootFrame.has_ordered w hn)).forward)

/-- Only the geometric comparisons and the two towers occur here.
All points are taken in the given normalization. -/
structure GeometricChart (Y : RootFrame P)
    (H : Affine.NormalExtension.Comparison C (divisor w k) (frobeniusPower M.openAction e))
    (A : M.OpenAction e) (hn : n ≤ Nat.card k) : Prop where
  onto : Function.Surjective H.map
  kernel : GeometricKernel t (divisor w k) C H.map
  inertia : OrderedInertia (M := M) (e := e) Y H
  collision : ∀ b ∈ representatives w, Line.Isolated Y H.map (mark _ t b)
  ordered : OrderedTower Y H A hn
  vertical : ∃ E : Set (A.Total × ℕ), CohomologyTower (B := primeCompletion (stabilizer w) t)
    (A := ProfiniteGrp.of A.Total) t (t^e) A.embed E A.lift ∧
    ∀ x d, (x,d) ∈ E → x⁻¹ ∈ (((H.unramified A).classes t).tests (has_point w hn)).forward

namespace GeometricChart
variable {hn : n ≤ Nat.card k} (T : GeometricChart Y H A hn)

include T in
theorem congruences (U : M.QuotientAction e) (large : n < t) (p ℓ : ℕ) (hp : p.Prime) (hl : ℓ.Prime)
    (a : p ≠ t) (b : ℓ ≠ t) :
    TangentialTower (P := ProfiniteGrp.of A.Total) p ℓ (M.push A U)
      (((H.unramified A).classes t).tests (has_point w hn)).forward := by
  have := Y.compact_subgroup (H.continuous_arithmetic A)
  have h := T.kernel.arithmetic_labels Y Fact.out large A
  have onto := H.onto A T.onto
  have op := Y.isOpen_subgroup (H.continuous_arithmetic A) onto h
  apply TangentialTower.cover (Q := ProfiniteGrp.of (Y.subgroup (H.arithmetic A)))
    (Y.subgroup (H.arithmetic A)).subtype continuous_subtype_val op.isOpenMap_subtype_val
  rw [Y.restricted_forward (H.unramified A) onto h _ (RootFrame.has_ordered w hn)]
  exact T.ordered U p ℓ hp hl a b

include T in
theorem tests (large : n < t) (hr : 0 < r) (small : r < t) (size : n < Nat.card k)
    (root : HasRoots k P) (U : M.QuotientAction e) :
    ChartTests M A U ((H.unramified A).classes t) (has_point w hn) := by
  refine ⟨C.classes _ (H.degree A),Line.polynomial_maps t (H.continuous_arithmetic A)
      (H.unramified A) (T.inertia.orders A U) (Nat.mul_pos (Nat.factorial_pos n) hr)
      (Line.prime_to_factorial large hr small),?_,T.congruences U large,T.vertical⟩
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨d,hd,conj⟩ := represented (t := t) b hb
  obtain ⟨f,nz,L,v,W,g,deg,hw,hg,c⟩ :=
    Line.branch_of_isolated A U large hr small size root T.kernel T.inertia (T.collision d hd)
  refine ⟨f,nz,L,v,W,g,deg,hw,hg,c.trans ?_⟩
  obtain ⟨a,e⟩ := isConj_iff.mp conj
  exact isConj_iff.mpr ⟨A.embed a,by rw [← map_inv,← map_mul,← map_mul,e]⟩

end GeometricChart

open Lean in
run_cmd do
  for name in [``representatives_finite, ``GeometricChart.congruences, ``GeometricChart.tests] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
