/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:48:52 +08:00
-/
import integrations.gln.MarkedTests
import integrations.gln.DiskCurves
import integrations.gln.Interpolation
import integrations.gln.TowerDensity
import CatLib.FusionCategory.Frobenius.BraidQuotient

/-! # A common open model for the marked braid tests

Use the curves in the cohomological comparison to prove density on
the open space. Point interpolation now supplies all finite-quotient
tests, and one rational branch per disk supplies both local arguments.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion Filter Braids ColoredBraid Sphere
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {G : Type} [Group G] {S : Set G} {r e t p ℓ : ℕ} [Fact p.Prime]
  {M : MarkedFrobenius S r t} {A : M.OpenAction e} {U : M.QuotientAction e}
  {Z : FrobeniusPoints A.Total}

/-- Test the open group and detect deformations on the power quotient. -/
structure OpenBraidTests (M : MarkedFrobenius S r t) (A : M.OpenAction e)
    (U : M.QuotientAction e) (Z : FrobeniusPoints A.Total) (p ℓ : ℕ) [Fact p.Prime] : Prop where
  listed : Listed Z
  through : Interpolation Z p ℓ (M.push A U)
  tower : CurveTower (A := ProfiniteGrp.of A.Total) p ℓ Z.forward
  vertical : ∃ E : Set (A.Total × ℕ), CohomologyTower (B := primeCompletion G t)
    (A := ProfiniteGrp.of A.Total) t (t^e) A.embed E A.lift ∧
    ∀ x d, (x,d) ∈ E → x⁻¹ ∈ Z.forward
  disks : ∀ x ∈ mark G t '' S, DiskCurve M A U Z p ℓ x
  detection : Dense Z.forward → Detection U.embed (projectPoints Z (M.push A U)).forward t (t^e) U.lift

theorem OpenBraidTests.dense (h : OpenBraidTests M A U Z p ℓ)
    (nt : Nontrivial (primeCompletion G t)) : Dense Z.forward := by
  obtain ⟨E,T,mem⟩ := h.vertical
  have d := T.dense (generates_over A) A.inclusion nt
  let i := Homeomorph.inv A.Total
  apply (i.surjective.denseRange.dense_image i.continuous d).mono
  rintro _ ⟨_,⟨⟨x,n⟩,m,rfl⟩,rfl⟩
  exact mem x n m

theorem OpenBraidTests.marked [Fact t.Prime] (h : OpenBraidTests M A U Z p ℓ)
    (nt : Nontrivial (primeCompletion G t)) :
    MarkedTests M A U (projectPoints Z (M.push A U)) p ℓ := by
  obtain ⟨E,T,mem⟩ := h.vertical
  refine ⟨OpenConstruction.marked h.listed (h.through.finite h.listed (h.dense nt)) h.tower
    (fun x hx => (h.disks x hx).inertia),⟨E,T,?_⟩,
    fun x hx => (h.disks x hx).boundary,h.detection (h.dense nt)⟩
  intro x d m
  exact ⟨_,mem x d m,map_inv _ _⟩

/-- A formulation using only interpolation, towers, branches and a
detection test on the marked models. -/
def OpenConfigurationTests : Prop :=
  ∀ {I : Type 1} {n : ℕ}, 4 ≤ n → ∀ (w : Fin n → I) (r e ℓ : ℕ),
    0 < r → 0 < e → ℓ.Prime →
      ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
        ∃ᶠ t : ℕ in atTop, ∃ (_ : Fact t.Prime) (ι : ℂ ≃+* ℂ_[t]) (L : LocalPair ι)
          (A : (L.model w r).OpenAction e) (U : (L.model w r).QuotientAction e)
          (Z : FrobeniusPoints A.Total), OpenBraidTests (L.model w r) A U Z p ℓ

theorem OpenConfigurationTests.marked (h : OpenConfigurationTests) : ConfigurationTests := by
  intro I n hn w r e ℓ hr he prime
  refine (h hn w r e ℓ hr he prime).mono fun p ⟨hp,f⟩ => ⟨hp,f.mono ?_⟩
  rintro t ⟨ht,ι,L,A,U,Z,test⟩
  exact ⟨ht,ι,L,A,U,_,test.marked (prime_braid_nontrivial ht.out (by omega) w)⟩

theorem theorem11_of_open_tests (arithmetic : OpenConfigurationTests) (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  theorem11_of_marked arithmetic.marked three sec inj

open Lean in
run_cmd do
  for name in [``Horizontal.dense, ``VerticalFamily.dense, ``CohomologyTower.dense,
      ``OpenBraidTests.dense, ``OpenBraidTests.marked, ``OpenConfigurationTests.marked,
      ``theorem11_of_open_tests] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
