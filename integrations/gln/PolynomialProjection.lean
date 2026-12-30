/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:05:16 +08:00
-/
import integrations.gln.RationalSection

/-! # Sections of polynomial projections over a finite field

The generic line has infinitely many rational points whenever
there is at least one horizontal variable. If the base field is
finite its geometric group is trivial, so the geometric sequence
still splits.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open Polynomial

variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
local notation "L₀" => FractionFieldClosure A
local notation "Ω" => FractionFieldClosure B
local notation "Γ₀" => FractionFieldGaloisGroup A
local notation "Γ" => FractionFieldGaloisGroup B

theorem finite_geo [Finite A] : Subsingleton (G0 A) := by
  have : Finite (FractionRing A) := Finite.of_surjective _
    (IsFractionRing.surjective_iff_isField.mpr (Finite.isField_of_domain A))
  have torsion (x : L₀) (n : x ≠ 0) : IsOfFinOrder x := by
    let E := IntermediateField.adjoin (FractionRing A) ({x} : Set L₀)
    have : FiniteDimensional (FractionRing A) E :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral (R := FractionRing A) x)
    have : Finite E := Module.finite_of_finite (FractionRing A)
    let z : E := IntermediateField.AdjoinSimple.gen (FractionRing A) x
    have h : z ≠ 0 := fun e => n (congrArg Subtype.val e)
    exact (algebraMap E L₀).toMonoidHom.isOfFinOrder
      ((Units.coeHom _).isOfFinOrder (isOfFinOrder_of_finite (Units.mk0 z h)))
  refine ⟨fun g h => Subtype.ext (AlgEquiv.ext fun x => ?_)⟩
  by_cases n : x = 0
  · simp [n]
  exact (g.property x (torsion x n)).trans (h.property x (torsion x n)).symm

theorem polynomial_splits [UniqueFactorizationMonoid B] (a : B ≃ₐ[A] Polynomial A)
    (P : Projection A B) {b : B} (nb : b ≠ 0) : (P.group b).Splits (G0 A) := by
  cases finite_or_infinite A with
  | inl f =>
    have := finite_geo (A := A)
    exact (P.group b).splits_of_trivial (G0 A)
  | inr inf =>
    have ok : ∃ x : A, (a b).eval x ≠ 0 := by
      by_contra! t
      exact nb (a.injective (by
        rw [map_zero]
        exact Polynomial.funext fun x => by rw [t,eval_zero]))
    obtain ⟨x,hx⟩ := ok
    let r := (Polynomial.evalRingHom x).comp a.toRingEquiv.toRingHom
    refine P.splits b r ?_ ?_ hx
    · intro z
      change (a (algebraMap A B z)).eval x = z
      rw [a.commutes]
      exact eval_C
    refine ⟨a.symm (X - C x),?_⟩
    ext y
    change a y ∈ RingHom.ker (Polynomial.evalRingHom x) ↔ y ∈ Ideal.span _
    rw [Polynomial.ker_evalRingHom,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
    constructor
    · intro d
      simpa using map_dvd a.symm d
    intro d
    simpa using map_dvd a d

theorem polynomial_projection (a : B ≃ₐ[A] Polynomial A) :
    Algebra.trdeg A B = 1 ∧ Nonempty (Projection A B) := by
  have h : aeval (a.symm X) = a.symm.toAlgHom := by
    ext
    simp
  have tr : Transcendental A (a.symm X) :=
    transcendental_iff_injective.mpr (by rw [h]; exact a.symm.injective)
  have gen : Algebra.adjoin A {a.symm X} = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval,h,AlgHom.range_eq_top]
    exact a.symm.surjective
  refine ⟨RealPushforwardTranscendenceDegree.trdeg gen tr,exists_projection gen tr ?_⟩
  intro x y e
  apply C_injective
  exact (a.commutes x).symm.trans ((congrArg a e).trans (a.commutes y))

/-- Isolate one of the coordinates over the ring of the others. -/
theorem isolate {J k : Type} [Field k] (j : J) :
    let R := MvPolynomial {i // i ≠ j} k
    let S := MvPolynomial J k
    ∃ (_ : Algebra R S), IsScalarTower k R S ∧ Nonempty (S ≃ₐ[R] Polynomial R) := by
  let R := MvPolynomial {i // i ≠ j} k
  let S := MvPolynomial J k
  let a : S ≃ₐ[k] Polynomial R := (MvPolynomial.renameEquiv k
    (Equiv.optionSubtypeNe j).symm).trans (MvPolynomial.optionEquivLeft k _)
  let v : R →+* S := a.symm.toRingEquiv.toRingHom.comp C
  let alg := v.toAlgebra
  have e (x : R) : a (algebraMap R S x) = C x := a.apply_symm_apply _
  refine ⟨alg,.of_algebraMap_eq fun x => a.injective ?_,
    ⟨{ a.toRingEquiv with commutes' := e }⟩⟩
  rw [a.commutes,e]
  rfl

open Lean in
run_cmd do
  for name in [``rational, ``exists_projection, ``Projection.inertia,
      ``Projection.lifts, ``Projection.splits, ``polynomial_splits,
      ``isolate, ``polynomial_projection] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end Relative
end CatLib.Frobenius.Gln
