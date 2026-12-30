/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:50:05 +08:00
-/
import integrations.gln.Transverse
import CatLib.FusionCategory.Frobenius.CollisionInertia

/-! # Branch tests from local containment on the ordered cover

Only the direction from valuation inertia to twists enters the local
comparison assumption. Kummer characters recover a generator and
specialization compares the resulting conjugacy class to the specified
one on the arithmetic group.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Line
open External.Companion External.Companion.Affine Polynomial
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open scoped Classical

open External
open Affine.NormalExtension ColoredCoordinates
open ArtinBraid ColoredBraid Sphere

variable {I : Type*} {n r e t : ℕ} {w : Fin n → I} {k : Type}
  [Field k] [Finite k] {P : NormalExtension (Base w k)}
  {C : Constants P k} {Y : RootFrame P}
  {M : MarkedFrobenius (twists (stabilizer w)) r t}
  {H : Affine.NormalExtension.Comparison C (divisor w k) (frobeniusPower M.openAction e)}
  (A : M.OpenAction e) (U : M.QuotientAction e)
  {m : primeCompletion (stabilizer w) t}

/-- A nonidentity meridian can be isolated on a transverse collision
of a subset of labels. The comparison need only give containment. -/
def Isolated (Y : RootFrame P) (f : C.degree.ker →* primeCompletion (stabilizer w) t)
    (m : primeCompletion (stabilizer w) t) : Prop :=
  m ≠ 1 → ∃ s : Set (Fin n), s.Nontrivial ∧
    ∀ (u : Slopes n k) (y : P.S →+* Cl (RatFunc k)), y ∘ Y.root = poly k ∘ u.line s →
      (∀ r, y (algebraMap (Base w k) _ r) =
        algebraMap (RatFunc k) _ (parameter (u.curve s w) r)) →
      ∀ W, below W = (origin k).val →
      ∃ x : C.degree.ker, Y.perm x.val = 1 ∧ IsConj (f x) m ∧
        ((localLifts C y W).map f : Set (primeCompletion (stabilizer w) t)) ⊆
          closure (Subgroup.zpowers (f x) : Set (primeCompletion (stabilizer w) t))

variable [Fact t.Prime] [CharP k t]

omit [Finite k] in
theorem prime_to_factorial (large : n < t) (hr : 0 < r) (small : r < t) :
    ((n.factorial*r : ℕ) : k) ≠ 0 := by
  have ht : t.Prime := Fact.out
  rw [Ne,CharP.cast_eq_zero_iff k t,ht.dvd_mul,ht.dvd_factorial]
  exact not_or.mpr ⟨not_le.mpr large,fun h => small.not_ge (Nat.le_of_dvd hr h)⟩

theorem branch_of_isolated (large : n < t) (hr : 0 < r) (small : r < t)
    (size : n < Nat.card k) (root : HasRoots k P)
    (h : GeometricKernel t (divisor w k) C H.map)
    (inertia : OrderedInertia (M := M) (e := e) Y H)
    (iso : Isolated Y H.map m) :
    Branch ((H.unramified A).classes t) U m := by
  obtain ⟨u⟩ := slopes size
  obtain ⟨W,hw⟩ := RankOneTwistsMain.up1 (origin k).val
  have orders := inertia.orders A U
  have pos := Nat.mul_pos (Nat.factorial_pos n) hr
  have ne := prime_to_factorial (k := k) large hr small
  by_cases ident : m = 1
  · let nz := u.good ∅ w
    obtain ⟨T⟩ := realization (H.continuous_arithmetic A) nz (H.unramified A)
    refine ⟨_,nz,ofSpecialization T t nz (H.unramified A) orders pos ne,
      origin k,W,1,origin_degree,hw,(InertiaGroupOfValuation.ValuationInertiaSubgroup₂ W).one_mem,?_⟩
    rw [ident,map_one,map_one]
  obtain ⟨s,hs,j⟩ := iso ident
  obtain ⟨y,tuple,above⟩ := u.lift s Y (poly k)
  obtain ⟨x,lab,conj,inside⟩ := j u y tuple above W hw
  obtain ⟨b,⟨g,hg,hb⟩,eq⟩ := generator Fact.out large root (primeToGroup_away Fact.out)
    H.cont h hw hs tuple above lab inside
  have nz := u.good s w
  obtain ⟨T⟩ := realization (H.continuous_arithmetic A) nz (H.unramified A)
  refine ⟨_,nz,ofSpecialization T t nz (H.unramified A) orders pos ne,
    origin k,W,g,origin_degree,hw,hg,?_⟩
  have c := Specialization.conjugate (H.unramified A) T (param_nonzero nz) y above
    (g := g) (b := b.val) hb
  rw [H.kernel,eq] at c
  apply c.trans
  obtain ⟨a,ha⟩ := isConj_iff.mp conj
  exact isConj_iff.mpr ⟨A.embed a,by rw [← map_inv,← map_mul,← map_mul,ha]⟩

open Lean in
run_cmd do
  for name in [``prime_to_factorial, ``branch_of_isolated] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Line
