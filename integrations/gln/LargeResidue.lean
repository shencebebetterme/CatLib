/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:54:06 +08:00
-/
import integrations.gln.ComparisonCriterion

/-! # A coefficient valuation with large residue field

The residue must contain a transcendental parameter. Send an entire
transcendence basis to independent variables, then dominate the
localization at the resulting prime ideal.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open IsLocalRing Cardinal
variable {L R : Type} [Field L] [CommRing R]

theorem lift_kernel {B : Type} [CommRing B] [IsDomain B]
    (i : R →+* L) (hi : Injective i) (f : R →+* B) :
    ∃ (A : ValuationSubring L) (j : R →+* A),
      (∀ x, (j x : L) = i x) ∧ ∀ x, residue A (j x) = 0 ↔ f x = 0 := by
  let I := RingHom.ker f
  have : I.IsPrime := RingHom.ker_isPrime f
  let D := Localization.AtPrime I
  have h : ∀ y : I.primeCompl, IsUnit (i y.val) := by
    intro y
    exact isUnit_iff_ne_zero.mpr (fun z => y.2 (hi (z.trans i.map_zero.symm) ▸ I.zero_mem))
  let u : D →+* L := IsLocalization.lift h
  obtain ⟨A,b,t⟩ := exists_factor_valuationRing u
  let v : D →+* A := u.codRestrict A.toSubring b
  have : IsLocalHom v := t
  refine ⟨A,v.comp (algebraMap R D),fun x => IsLocalization.lift_eq h x, fun x => ?_⟩
  rw [RingHom.comp_apply,residue_eq_zero_iff]
  change ¬ IsUnit (v _) ↔ _
  rw [isUnit_map_iff,IsLocalization.AtPrime.isUnit_to_map_iff D I]
  exact not_not

private theorem reflect {B D : Type} [CommRing B] [CommRing D]
    (f : R →+* B) (g : R →+* D) (h : ∀ x, f x = 0 ↔ g x = 0)
    {x y : R} (e : f x = f y) : g x = g y := by
  rw [← sub_eq_zero,← map_sub,← h,map_sub,e,sub_self]

variable [IsAlgClosed L] [IsDomain R] [Algebra R L] [FaithfulSMul R L]

theorem large_residue (f : R →+* K) (hR : #R ≤ ℵ₀) (hL : ℵ₀ < #L) :
    ∃ (A : ValuationSubring L) (j : R →+* A),
      (∀ x, (j x : L) = algebraMap R L x) ∧
      (∀ x, residue A (j x) = 0 ↔ f x = 0) ∧ #(ResidueField A) = #L := by
  obtain ⟨S,h⟩ := exists_isTranscendenceBasis R L
  let u : S → L := Subtype.val
  have eq := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' u h hR hL
  let i : MvPolynomial S R →+* L := (MvPolynomial.aeval u).toRingHom
  obtain ⟨A,j,b,t⟩ := lift_kernel i h.1 (MvPolynomial.map (σ := S) f)
  refine ⟨A,j.comp MvPolynomial.C,?_,?_,le_antisymm ?_ ?_⟩
  · intro x
    rw [RingHom.comp_apply,b]
    exact MvPolynomial.aeval_C _ _
  · intro x
    rw [RingHom.comp_apply,t,MvPolynomial.map_C]
    exact map_eq_zero_iff _ (MvPolynomial.C_injective S K)
  · exact (mk_le_of_surjective (residue_surjective (R := A))).trans (mk_subtype_le _)
  rw [eq]
  refine mk_le_of_injective (f := fun i => residue A (j (MvPolynomial.X i))) ?_
  intro x y e
  have z := reflect ((residue A).comp j) (MvPolynomial.map (σ := S) f) t
    (x := MvPolynomial.X x) (y := MvPolynomial.X y) e
  rw [MvPolynomial.map_X,MvPolynomial.map_X] at z
  exact MvPolynomial.X_injective z

end Modular

open Lean in
run_cmd do
  for name in [``Modular.lift_kernel, ``Modular.large_residue] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
