/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:52:13 +08:00
-/
import integrations.gln.VerticalMoments
import CatLib.FusionCategory.Frobenius.ShrinkComparison

/-! # Leading cohomology spectra in a tower of curves

The tower is specified entirely by groups, maps, point tests and curves.
Summing along all fibers gives a single map that recovers the leading
invariant spectrum. This supplies the invariant comparison at every step.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {M B Q A U : ProfiniteGrp.{0}} {V W : Type}
  {p ℓ t q : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact t.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl t}
  {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
  {i : M →* B} {π : B →* Q} {j : B →* A} {k : Q →* U} {f : A →* U}
  {D : Set (A × ℕ)} {E : Set (U × ℕ)} {S : FiberSequence j k i π f}

/-- A horizontal test curve with the same field of constants. Its
Frobenius lift may differ from the given one by a geometric element. -/
def Horizontal (k : Q →* U) (E : Set (U × ℕ)) (p : ℕ) (a : U) : Prop :=
  ∃ (Y H : ProfiniteGrp.{0}) (r : Y →* H) (g : H →* U) (C : AffineCurve r p)
    (F : C.Constants) (b : Q), NormalInclusion r ∧ Continuous g ∧
      (g.comp r).range = k.range ∧ a = k b * g (C.map F.lift) ∧
      C.Points {x | (g x.1,x.2) ∈ E}

theorem Horizontal.compares (N : NormalInclusion k) (hp : ℓ ≠ p) (ht : t ≠ p)
    {a : U} (h : Horizontal k E p a) {R : ℝ} (hr : 0 < R) :
    N.ComparesInvariants κ.toRingHom ι.toRingHom E a R := by
  obtain ⟨Y,H,r,g,C,F,b,n,c,cover,rfl,h⟩ := h
  exact NormalInclusion.ComparesInvariants.lift (N.compares_of_cover n g c cover
    (AffineCurve.compares_invariants (κ := κ) (ι := ι) n F hp ht h hr)) b

/-- A presentation for the weight argument. Each step only asks for a
section of the exact sequence on the geometric groups. -/
inductive CohomologyTower (p q : ℕ) : {B A : ProfiniteGrp.{0}} → (B →* A) →
    Set (A × ℕ) → A → Prop where
  | point {B A : ProfiniteGrp.{0}} [Subsingleton B] {j : B →* A}
      {D : Set (A × ℕ)} {a : A} (powers : ∀ n : ℕ, 0 < n → (a^n,n) ∈ D) :
      CohomologyTower p q j D a
  | curve {B A : ProfiniteGrp.{0}} {j : B →* A} {D : Set (A × ℕ)}
      (C : AffineCurve j p) (F : C.Constants) (b : B) (tests : C.Points D) :
      CohomologyTower p q j D (j b * C.map F.lift)
  | step {M B Q A U : ProfiniteGrp.{0}} {i : M →* B} {π : B →* Q}
      {j : B →* A} {k : Q →* U} {f : A →* U} {D : Set (A × ℕ)}
      {E : Set (U × ℕ)} {a : A} (S : FiberSequence j k i π f)
      (vertical : VerticalFamily S D E p q)
      (base : CohomologyTower p q k E (f a)) : CohomologyTower p q j D a

  | shrink {B Q A U : ProfiniteGrp.{0}} {j : B →* A} {k : Q →* U}
      {s : B →* Q} {t : A →* U} {L : Set (A × ℕ)} {E : Set (U × ℕ)}
      {D : Set B} {a : A} (F : FrobeniusMap j k s t) (gen : TameKernel p s D)
      (tests : F.DivisorTests D E q a) (pts : ∀ x n, (x,n) ∈ L → (t x,n) ∈ E)
      (openPart : CohomologyTower p q j L a) : CohomologyTower p q k E (t a)

/-- A single additive map works for every coefficient prime different
from the residue characteristic. -/
theorem CohomologyTower.moments (hp : ℓ ≠ p) (hq : 1 < q)
    {a : A} (H : CohomologyTower p q j D a) :
    ∃ P : PointSumMap D, ∀ {t : ℕ} [Fact t.Prime] {ι : ℂ ≃+* PadicAlgCl t}, t ≠ p →
      ∀ N : NormalInclusion j, N.Recovers ι.toRingHom P a := by
  induction H with
  | @point B A _ j D a powers =>
    have m : (a,1) ∈ D := by simpa only [pow_one] using powers 1 Nat.one_pos
    exact ⟨_,fun {_} _ {_} _ N => N.recovers_point _ m⟩
  | curve C F b tests =>
    exact ⟨_,fun {_} _ {_} ht N => AffineCurve.recovers F hp N tests b ht⟩
  | @step M B Q A U i π j k f D E a T vertical _ ih =>
    obtain ⟨P,u⟩ := ih
    obtain ⟨g,v⟩ := vertical.sum_exists hp hq P a
    exact ⟨g,fun {_} _ {_} ht _ => v ht (u ht T.base)⟩
  | shrink F _ _ pts _ ih =>
    obtain ⟨P,u⟩ := ih
    exact ⟨_,fun {_} _ {_} ht _ => F.recover_of_open pts (u ht F.source)⟩

theorem CohomologyTower.compares (hp : ℓ ≠ p) (ht : t ≠ p) (hq : 1 < q)
    {a : A} (H : CohomologyTower p q j D a) (N : NormalInclusion j) :
    N.ComparesFirst κ.toRingHom ι.toRingHom D a (middleRadius q) := by
  induction H with
  | point _ => exact N.trivial_first _ _ _ _ _
  | curve C F b tests =>
    exact NormalInclusion.ComparesFirst.lift
      (AffineCurve.compares_first (κ := κ) (ι := ι) N F hp ht tests _) b
  | step T vertical base ih =>
    obtain ⟨_,w⟩ := base.moments hp hq
    exact vertical.induction_step hp ht (Nat.zero_lt_of_lt hq) (ih T.base)
      (NormalInclusion.Recovers.compares T.base (w hp T.base) (w ht T.base)
        (middleRadius_pos (Nat.zero_lt_of_lt hq)))
  | shrink F gen tests pts _ ih =>
    exact F.compare_of_open gen ((Nat.coprime_primes Fact.out Fact.out).mpr hp)
      ((Nat.coprime_primes Fact.out Fact.out).mpr ht) hq tests pts (ih F.source)

open Lean in
run_cmd do
  for name in [``compact_coefficients, ``AffineCurve.finite_cycles,
    ``AffineCurve.moment_trace, ``AffineCurve.recovers, ``VerticalFamily.sum_exists,
    ``FrobeniusMap.shrink_roots, ``FrobeniusMap.compare_of_open,
    ``CohomologyTower.moments, ``VerticalFamily.induction_step, ``Horizontal.compares, ``CohomologyTower.compares] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
