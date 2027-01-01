/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:57:50 +08:00
-/
import integrations.gln.GeometricTwists

/-! # Chebotarev classes at every sufficiently large admissible degree

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). We retain the degrees in the fixed-point
argument of Curves/Chebotarev/Reduction.lean and exclude a finite set
using a uniform bound on the residue-field sizes there.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open FunctionFieldChebotarev
open scoped TensorProduct
namespace Synchronous
open Filter IsLocalRing
variable {k E T : Type} [Field k] [Finite k] [Field E] [Algebra k E] [Field T] [Algebra E T]
    [FiniteDimensional E T] [IsGalois E T]

theorem classes (f : B.IsFunField k E) {σ : T ≃ₐ[E] T}
    (W : ConstantExtensionTwist k E T σ) {Z : Set (ValuationSubring E)} (hZ : Z.Finite) :
    ∀ᶠ t : ℕ in atTop, ∃ v ∈ ChebSet (ka := k) σ, v ∉ Z ∧
      Nat.card (ResidueField v) = Nat.card k ^ (W.a * (1 + W.o*t)) := by
  have counts := constantTwistClassCounts_of_periodicPlace twisted_frobenius_class_count_holds
    degreeOneDivisorOfCounts_holds periodicPlaceExists_holds chebotarev_degree_holds
  have lower := classCountsForceFixedPoints_of_parts chebotarev_rationality_holds
    chebotarev_power_sum_estimate_holds
  obtain ⟨g,h,c⟩ := counts k E T f inferInstance inferInstance σ W
  obtain ⟨fin,C,upper⟩ := chebotarev_degree_holds k E T f inferInstance inferInstance σ W
  have q : 2 ≤ Nat.card k := Finite.one_lt_card
  have Q : 2 ≤ Nat.card k ^ W.a := q.trans (Nat.le_self_pow (Nat.ne_of_gt W.a_pos) _)
  obtain ⟨b,r⟩ := lower _ _ _ g h Q fin c
  obtain ⟨N,w⟩ := chebotarev_asymptotics_holds (Nat.card k) C q
  obtain ⟨M,l⟩ := (hZ.image fun v : ValuationSubring E => Nat.card (ResidueField v)).bddAbove
  filter_upwards [eventually_ge_atTop (b+N+M+1)] with t ht
  let s := 1 + W.o*t
  have st : t ≤ s := (Nat.le_mul_of_pos_left _ W.o_pos).trans (Nat.le_add_left _ _)
  have sa : s ≤ W.a*s := Nat.le_mul_of_pos_left _ W.a_pos
  have lo := r s (by omega)
  rw [← pow_mul] at lo
  have hi := upper s (by omega) (Nat.add_mul_mod_self_left 1 W.o t)
  have ex : ∃ v ∈ ChebSet (ka := k) σ,
      Nat.card (ResidueField v) = Nat.card k ^ (W.a*s) := by
    by_contra no
    simp only [no,not_false_eq_true,and_true] at hi
    have bad := w (W.a*s) (by omega)
    rw [mul_assoc 2,mul_assoc 2] at bad
    exact (not_le.mpr bad) (lo.trans (Nat.mul_le_mul_left _ hi))
  obtain ⟨v,hv,hc⟩ := ex
  refine ⟨v,hv,fun m => ?_,hc⟩
  have small : Nat.card (ResidueField v) ≤ M := l ⟨v,m,rfl⟩
  rw [hc] at small
  have big : W.a*s < Nat.card k ^ (W.a*s) := Nat.lt_pow_self (by omega)
  omega

variable [Algebra k T] [IsScalarTower k E T]

def degree (k E T : Type) [Field k] [Field E] [Field T] [Algebra E T]
    [Algebra k T] (t : ℕ) :=
  finrank k (algebraicClosure k T) * (1 + Nat.card (T ≃ₐ[E] T)*t)

theorem geometric_classes (f : B.IsFunField k E) (σ : T ≃ₐ[E] T)
    (fixed : ∀ x : T, IsAlgebraic k x → σ x = x)
    {Z : Set (ValuationSubring E)} (hZ : Z.Finite) :
    ∀ᶠ t : ℕ in atTop, ∃ v ∈ ChebSet (ka := k) σ, v ∉ Z ∧
      Nat.card (ResidueField v) = Nat.card k ^ degree k E T t := by
  obtain ⟨W,a,o⟩ := geometric_twist f σ fixed
  simpa only [degree,a,o] using classes f W hZ

end Synchronous

open Lean in
run_cmd do
  for name in [``Synchronous.classes, ``Synchronous.geometric_classes] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
