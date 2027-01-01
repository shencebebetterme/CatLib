/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:52:29 +08:00
-/
import integrations.gln.ResidueParameters
import integrations.gln.WeakMatching

/-! # The residue comparison suffices for both ordered tests

The added line and the finite-order twist only multiply the number
of possible traces in a fixed degree by a bounded constant.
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


open Cv

/-- Add the inverse determinant character to the given system. The
geometric Frobenius on this line acts by the arithmetic determinant. -/
def Augmented (A : ThreePointSystem ℓ p k V ρ)
    (Z : Finset (P k (RatFunc k))) (a : P k (RatFunc k) → SeriesClosure ℓ) : Prop :=
  ∀ v ∉ Z, ∀ m (g : Rational.geometric k),
    PointOver v.val m (Rational.includeGeo k g * A.lift ^ m) →
    a v = A.frobeniusTrace g m + LinearMap.det (ρ g)

def Compared (A : ThreePointSystem ℓ p k V ρ) : Prop :=
  ∃ (L : Type) (_ : Field L) (s : Specialization L (SeriesClosure ℓ))
    (F : AdditiveCharacterFrame k (RatFunc k) L) (w : Sat k (RatFunc k) L)
    (r : ℕ) (a : P k (RatFunc k) → SeriesClosure ℓ),
    Nonempty (L ≃+* ℂ) ∧ Place s ∧ F.IsAdmissibleAdditiveCharacterFrame ∧
    Lifts s F (r+2) w a ∧ Augmented A F.T a ∧ LocalComparison s F (w.mul (chS F.pi F.ch)) r

theorem Compared.bound [CharP k p] (ne : ℓ ≠ p) {A : ThreePointSystem ℓ p k V ρ}
    (b : Compared A) : A.boundedValues := by
  obtain ⟨L,_,s,F,w₀,r,a,hl,P₀,hF,l,t,c⟩ := b
  have unit : (Nat.card k : SeriesClosure ℓ) ≠ 0 := nonzero (k := k) ne
  obtain ⟨N,φ,h,nz,ev⟩ := l.realizes hF P₀ hl unit c
  have pos : 0 < r+2 := by omega
  let Z := (F.T : Set (P k (RatFunc k)))
  have f : Z.Finite := F.T.finite_toSet
  have q : (Nat.card k : ZMod ℓ) ≠ 0 := fun e => nonzero (k := k) ne (by
    rw [← map_natCast (algebraMap (ZMod ℓ) (SeriesClosure ℓ)),e,map_zero])
  have glob : B.IsFunField k (RatFunc k) := RatFuncLinearPrimes.isFunField
  obtain ⟨d,u⟩ := eigenvalue_bound glob q pos h nz
  let D := A.det.toFinset
  let T := (finite_twists hF).toFinset
  refine ⟨_,(f.union N.support.finite_toSet).image Subtype.val,d * (T.card * D.card),fun m => ?_⟩
  obtain ⟨S,b,e⟩ := u m
  let sq := s.val F.sq ^ ((r+1)*m)
  have sqn : sq ≠ 0 := pow_ne_zero _ (P₀.square_root hF unit).2.2
  refine ⟨(S ×ˢ T ×ˢ D).image (fun x => (s.val x.2.1)⁻¹ * (sq⁻¹ * x.1) - x.2.2),
    Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_product,Finset.card_product]
    exact Nat.mul_le_mul_right _ b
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
  have wo : w ∉ F.T := fun z => ho (.inl z)
  refine Finset.mem_image.mpr ⟨(_,twistAt F w,LinearMap.det (ρ g)),Finset.mem_product.mpr
    ⟨e ⟨w,eqN,eq,ev w wo⟩,Finset.mem_product.mpr
      ⟨(finite_twists hF).mem_toFinset.mpr ⟨w,rfl⟩,A.det.mem_toFinset.mpr ⟨g,rfl⟩⟩⟩,?_⟩
  dsimp only
  rw [eq,t w wo m g po,inv_mul_cancel_left₀ sqn,
    inv_mul_cancel_left₀ (twist_integral hF P₀ w).2.2,add_sub_cancel_right]

def Comparisons (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (V : Type) [AddCommGroup V]
    [Module (SeriesClosure ℓ) V] [FiniteDimensional (SeriesClosure ℓ) V]
    (ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V)
    (A : ThreePointSystem ℓ p k V ρ), Compared A

theorem comparison_bound (b : Unbounded (fun ℓ _ p => Comparisons ℓ p)) : BoundedTraces := by
  intro ℓ _ h N
  obtain ⟨p,hp,l,a⟩ := b ℓ h (max ℓ N)
  refine ⟨p,hp,(le_max_right ℓ N).trans_lt l,?_⟩
  intro k _ _ _ V _ _ _ ρ A
  exact (a k V ρ A).bound ((le_max_left ℓ N).trans_lt l).ne

theorem comparison_ordered (b : Unbounded (fun ℓ _ p => Comparisons ℓ p)) :
    OrderedForms ∧ OrderedBoundary :=
  ordered_of_bounded (comparison_bound b)

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Compared.bound, ``Modular.comparison_bound, ``Modular.comparison_ordered] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
