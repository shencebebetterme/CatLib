/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:15:11 +08:00
-/
import integrations.gln.OpenBraidTests
import integrations.gln.LineDetection
import CatLib.FusionCategory.Frobenius.ColoredCoordinates

/-! # Specialization on the colored configuration chart

The geometric data on the principal open can be chosen before either
coefficient prime. The chart supplies the finite point lists in every
degree. Its polynomial maps suffice for interpolation and the boundary
tests. They also detect rigidity on the geometric power quotient. The three categorical inputs are kept explicit.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion Filter Braids ColoredBraid Sphere
open ColoredCoordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {G J k : Type} [Group G] [Finite J] [Field k] [Finite k]
  {S : Set G} {r e t p ℓ : ℕ} [Fact t.Prime] [CharP k t]
  {M : MarkedFrobenius S r t} {A : M.OpenAction e} {U : M.QuotientAction e}
  {D : MvPolynomial J k} {C : Affine.Classes D t A.Total}
  {b : ∃ d : ℕ+, Nonempty (Affine.Point D t d)}

structure ChartTests (M : MarkedFrobenius S r t) (A : M.OpenAction e)
    (U : M.QuotientAction e) (C : Affine.Classes D t A.Total)
    (b : ∃ d : ℕ+, Nonempty (Affine.Point D t d)) : Prop where
  degree : Line.PointDegrees C A.right
  curves : Line.PolynomialMaps C (M.push A U)
  branches : ∀ x ∈ mark G t '' S, Line.Branch C U x
  tower : ∀ p ℓ : ℕ, p.Prime → ℓ.Prime → p ≠ t → ℓ ≠ t →
    TangentialTower (P := ProfiniteGrp.of A.Total) p ℓ (M.push A U) (C.tests b).forward
  vertical : ∃ E : Set (A.Total × ℕ), CohomologyTower (B := primeCompletion G t)
    (A := ProfiniteGrp.of A.Total) t (t^e) A.embed E A.lift ∧
    ∀ x d, (x,d) ∈ E → x⁻¹ ∈ (C.tests b).forward

theorem ChartTests.openTests [Fact p.Prime] [Fact ℓ.Prime] (h : ChartTests M A U C b)
    (card : Nat.card k = t^e) (hp : p ≠ t) (hl : ℓ ≠ t) :
    OpenBraidTests M A U (C.tests b) p ℓ :=
  ⟨⟨C.lists b,rfl⟩,h.curves.interpolation b hp hl,h.tower p ℓ Fact.out Fact.out hp hl,
    h.vertical,fun x hx => (h.branches x hx).disk hp hl card h.degree b,fun d => by
      apply Or.inl
      rw [← card]
      exact h.curves.detect b d (A.induced_continuous U _ _) (M.push_onto A U) h.degree⟩

/-- The finite-field tests for monic factors of the indicated degrees
with separable product. The coefficient index type has n elements even
for labels in the next universe. -/
def ColoredTests : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ (w : Fin n → I) (r e : ℕ), 0 < r → 0 < e →
    ∃ᶠ t : ℕ in atTop, ∃ (_ : Fact t.Prime) (ι : ℂ ≃+* ℂ_[t]) (L : LocalPair ι)
      (A : (L.model w r).OpenAction e) (U : (L.model w r).QuotientAction e)
      (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k t)
      (C : Affine.Classes (divisor w k) t A.Total), Nat.card k = t^e ∧
        ∀ h : n ≤ Nat.card k, ChartTests (L.model w r) A U C (has_point w h)

theorem ColoredTests.openTests (h : ColoredTests) : OpenConfigurationTests := by
  intro I n hn w r e ℓ hr he prime
  have : Fact ℓ.Prime := ⟨prime⟩
  have many : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  refine many.mono fun p hp => ?_
  have fact : Fact p.Prime := ⟨hp⟩
  refine ⟨fact,?_⟩
  refine ((h hn w r e hr he).and_eventually ((eventually_gt_atTop p).and
    ((eventually_gt_atTop ℓ).and (eventually_ge_atTop n)))).mono ?_
  rintro t ⟨⟨ht,ι,L,A,U,k,f,fin,ch,C,size,T⟩,x,y,z⟩
  have bound : n ≤ Nat.card k := size.symm ▸ z.trans (Nat.le_self_pow he.ne' _)
  exact ⟨ht,ι,L,A,U,_,(T bound).openTests size x.ne y.ne⟩

theorem theorem11_of_colored_tests (arithmetic : ColoredTests) (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  theorem11_of_open_tests arithmetic.openTests three sec inj

open Lean in
run_cmd do
  for name in [``ChartTests.openTests, ``ColoredTests.openTests, ``theorem11_of_colored_tests] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
