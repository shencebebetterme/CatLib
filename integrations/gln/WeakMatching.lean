/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:15:39 +08:00
-/
import integrations.gln.HeckeValueBound

/-! # An automorphy criterion with no restriction on the constant terms

Only the existence of an automorphic eigenfunction with the prescribed
first eigenvalues is an input. Both uniformity per degree and the
simultaneous Chebotarev assertion are supplied by this integration.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open External External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line

variable {p : ℕ} [Finite k] {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V}

/-- The rank and level on the automorphic side are arbitrary. Even the
nonzero normalization may be chosen separately for each degree. -/
def WeakMatches (A : ThreePointSystem ℓ p k V ρ) : Prop :=
  ∃ (r : ℕ) (N : B.HDiv k (RatFunc k)) (φ : Fam k (RatFunc k) r → SeriesClosure ℓ)
    (c : ℕ → SeriesClosure ℓ) (Z : Set (P k (RatFunc k))),
    0 < r ∧ IsLeftRightInvariantOfLevel ⊤ N φ ∧
    (∃ g, IsAdelicFamily g ∧ φ g ≠ 0) ∧ (∀ m, c m ≠ 0) ∧ Z.Finite ∧
    ∀ v ∉ Z, ∀ m (g : Rational.geometric k),
      PointOver v.val m (Rational.includeGeo k g * A.lift ^ m) →
      HeckeAt φ v 1 (c v.deg * A.frobeniusTrace g m)

def WeakAutomorphy (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (V : Type) [AddCommGroup V]
    [Module (SeriesClosure ℓ) V] [FiniteDimensional (SeriesClosure ℓ) V]
    (ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V)
    (A : ThreePointSystem ℓ p k V ρ), WeakMatches A

theorem weaker [CharP k p] (ne : ℓ ≠ p) {A : ThreePointSystem ℓ p k V ρ}
    (b : Matches A) : WeakMatches A := by
  obtain ⟨N,φ,sq,Z,h,nz,s,f,t⟩ := b
  have u : sq ≠ 0 := fun e => nonzero (k := k) ne (by rw [← s,e]; simp)
  exact ⟨_,N,φ,fun d => sq ^ ((finrank (SeriesClosure ℓ) V - 1) * d),Z,
    lt_of_lt_of_le (by decide) A.rank,isC0_au_top ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩,
    nz,fun _ => pow_ne_zero _ u,f,t⟩

theorem weak_bound [CharP k p] (ne : ℓ ≠ p) {A : ThreePointSystem ℓ p k V ρ}
    (b : WeakMatches A) : A.boundedValues := by
  obtain ⟨r,N,φ,c,Z,pos,h,nz,hc,f,t⟩ := b
  have q : (Nat.card k : ZMod ℓ) ≠ 0 := fun e => nonzero (k := k) ne (by
    rw [← map_natCast (algebraMap (ZMod ℓ) (SeriesClosure ℓ)),e,map_zero])
  have glob : B.IsFunField k (RatFunc k) := RatFuncLinearPrimes.isFunField
  obtain ⟨d,u⟩ := eigenvalue_bound glob q pos h nz
  refine ⟨_,(f.union N.support.finite_toSet).image Subtype.val,d,fun m => ?_⟩
  obtain ⟨S,a,e⟩ := u m
  refine ⟨S.image (fun x => (c m)⁻¹*x),Finset.card_image_le.trans a,?_⟩
  rintro _ ⟨v,hv,g,po,rfl⟩
  let w : P k (RatFunc k) := ⟨v,algebraMap_const_mem_valuationSubring₂ v,po.1⟩
  have ho : w ∉ Z ∪ (N.support : Set (P k (RatFunc k))) := fun z => hv ⟨w,z,rfl⟩
  have eq : w.deg = m := by
    have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    obtain ⟨W,l,_⟩ := po.2.2.2
    have ca := card_at (v := w) (t := p) glob l
    change below W = v at l
    rw [l] at ca
    exact Nat.pow_right_injective (show 2 ≤ Nat.card k from Finite.one_lt_card)
      (ca.symm.trans po.2.2.1)
  have eqN : N w = 0 := Finsupp.notMem_support_iff.mp (fun z => ho (.inr z))
  refine Finset.mem_image.mpr ⟨_,e ⟨w,eqN,eq,t w (fun z => ho (.inl z)) m g po⟩,?_⟩
  rw [eq,inv_mul_cancel_left₀ (hc m)]

theorem weak_finite [CharP k p] (ne : ℓ ≠ p) {A : ThreePointSystem ℓ p k V ρ}
    (b : WeakMatches A) : (range ρ).Finite :=
  A.finite_of_bounded (same_degree_density k) (weak_bound ne b)

theorem weak_bounded (b : Unbounded (fun ℓ _ p => WeakAutomorphy ℓ p)) : BoundedTraces := by
  intro ℓ _ h N
  obtain ⟨p,hp,l,a⟩ := b ℓ h (max ℓ N)
  refine ⟨p,hp,(le_max_right ℓ N).trans_lt l,?_⟩
  intro k _ _ _ V _ _ _ ρ A
  exact weak_bound ((le_max_left ℓ N).trans_lt l).ne (a k V ρ A)

theorem weak_all_lengths (b : Unbounded (fun ℓ _ p => WeakAutomorphy ℓ p))
    {r : ℕ} (hr : 0 < r) : AllLengths r :=
  all_lengths_of_bounded (weak_bounded b) hr

theorem weak_ordered (b : Unbounded (fun ℓ _ p => WeakAutomorphy ℓ p)) :
    OrderedForms ∧ OrderedBoundary :=
  ordered_of_bounded (weak_bounded b)

end Modular

open Lean in
run_cmd do
  for name in [``Modular.weaker, ``Modular.weak_bound, ``Modular.weak_finite,
      ``Modular.weak_bounded, ``Modular.weak_all_lengths, ``Modular.weak_ordered] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
