/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:56:54 +08:00
-/
import integrations.gln.LargeResidue

/-! # Specialization into the algebraic closure of the Laurent series field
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

open IsLocalRing Cardinal
variable {L : Type} [Field L]

theorem series_cardinality (ℓ : ℕ) [Fact ℓ.Prime] : #(SeriesClosure ℓ) = 𝔠 := by
  let e : Series ℓ ≃ (ℕ → ZMod ℓ) :=
    ⟨fun p n => PowerSeries.coeff n p,PowerSeries.mk,
      fun p => PowerSeries.ext fun n => PowerSeries.coeff_mk _ _,
      fun f => funext fun n => PowerSeries.coeff_mk _ _⟩
  have nl : 2 ≤ #(ZMod ℓ) := by
    rw [mk_fintype,ZMod.card]
    exact_mod_cast (Fact.out : ℓ.Prime).two_le
  have q : #(FractionRing (Series ℓ)) = 𝔠 := by
    rw [Cardinal.mk_fractionRing,mk_congr e,← power_def,mk_nat]
    exact le_antisymm ((power_le_power_right mk_le_aleph0).trans_eq aleph0_power_aleph0)
      (two_power_aleph0.ge.trans (power_le_power_right nl))
  exact le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing (Series ℓ)) _).trans
    (max_le q.le aleph0_le_continuum)) (q.ge.trans
      (mk_le_of_injective (algebraMap _ _).injective))

def reduce_at (A : ValuationSubring L) (e : ResidueField A ≃+* E) : Specialization L E :=
  ⟨A.toSubring,e.toRingHom.comp (residue A)⟩

theorem place_at (A : ValuationSubring L) (e : ResidueField A ≃+* E) :
    Place (reduce_at A e) := by
  refine ⟨A.mem_or_inv_mem,fun x hx u => ?_,fun a => ?_⟩
  · rw [Specialization.apply hx] at u
    let y : A := ⟨x,hx⟩
    have n : residue A y ≠ 0 := fun z => u ((congrArg e z).trans e.map_zero)
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit y).mp n)
    have eq : x * (z:L) = 1 := congrArg Subtype.val hz
    rw [inv_eq_of_mul_eq_one_right eq]
    exact z.2
  obtain ⟨x,t⟩ := residue_surjective (e.symm a)
  exact ⟨x,x.2,(Specialization.apply (s := reduce_at A e) x.2).trans
    ((congrArg e t).trans (e.apply_symm_apply _))⟩

theorem place_over (R : Subring L) (f : R →+* K) [CharP K ℓ] [IsAlgClosed L]
    (hR : #R ≤ ℵ₀) (hL : #L = 𝔠) :
    ∃ s : Specialization L (SeriesClosure ℓ), Place s ∧ R ≤ s.O ∧
      ∀ x : R, s.val x = 0 ↔ f x = 0 := by
  obtain ⟨A,j,b,t,c⟩ := large_residue f hR (aleph0_lt_continuum.trans_eq hL.symm)
  have : CharP (ResidueField A) ℓ := by
    refine (CharP.charP_iff_prime_eq_zero (Fact.out : ℓ.Prime)).mpr ?_
    simpa using (t (ℓ : R)).mpr (by simp [CharP.cast_eq_zero])
  have := ValuedDescent.closed_residue A
  have : CharP (SeriesClosure ℓ) ℓ :=
    ((algebraMap (ZMod ℓ) (SeriesClosure ℓ)).charP_iff
      (algebraMap (ZMod ℓ) (SeriesClosure ℓ)).injective ℓ).mp inferInstance
  obtain ⟨e⟩ : Nonempty (ResidueField A ≃+* SeriesClosure ℓ) :=
    IsAlgClosed.ringEquiv_of_equiv_of_char_eq ℓ
      (aleph0_lt_continuum.trans_eq (c.trans hL).symm)
        (Cardinal.eq.mp ((c.trans hL).trans (series_cardinality ℓ).symm))
  let s := reduce_at A e
  refine ⟨s,place_at A e,?_,fun x => ?_⟩
  · intro x hx
    exact (show (j ⟨x,hx⟩:L) = x from b _ ) ▸ (j ⟨x,hx⟩).2
  rw [show (x:L) = (j x : L) from (b x).symm,Specialization.apply (s := s) (j x).2]
  change e (residue A (j x)) = 0 ↔ _
  exact (map_eq_zero_iff _ e.injective).trans (t x)

end Modular

open Lean in
run_cmd do
  for name in [``Modular.series_cardinality, ``Modular.place_at, ``Modular.place_over] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
