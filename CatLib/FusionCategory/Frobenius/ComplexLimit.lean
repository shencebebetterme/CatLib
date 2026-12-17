/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:04:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitValues
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Returning from the limit field to the complex numbers

The limit over a countable index set has cardinality continuum. A field
isomorphism from the complex numbers to the limit field can agree with
the constant embedding on any prescribed countable coefficient field.
This allows the original numerical data to be kept fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit
open Filter ValuedDescent IsLocalRing Cardinal
open scoped Classical NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (U : Ultrafilter ℕ) (w : AbsoluteValue ℂ ℝ≥0)

theorem limit_cardinal : #(FieldLimit U w) = 𝔠 := by
  refine le_antisymm ?_ (mk_complex ▸ mk_le_of_injective (incl U w).injective)
  calc
    #(FieldLimit U w) ≤ #(B U w) := mk_le_of_surjective (residue_surjective (R := B U w))
    _ ≤ #(Ultra U ℂ) := mk_subtype_le _
    _ ≤ #(ℕ → ℂ) := mk_le_of_surjective (surj U)
    _ = 𝔠 := by simp [mk_complex, continuum_power_aleph0]

theorem complex_equiv (A : Type) [Field A] [Countable A] [Algebra A ℂ] :
    ∃ e : ℂ ≃+* FieldLimit U w, ∀ a : A, e (algebraMap A ℂ a) =
      incl U w (algebraMap A ℂ a) := by
  let L := FieldLimit U w
  let : IsAlgClosed L := closed U w
  let : Algebra A L := ((incl U w).comp (algebraMap A ℂ)).toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A L
  have hcs := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    mk_le_aleph0 (by rw [mk_complex]; exact aleph0_lt_continuum)
  have hct := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    mk_le_aleph0 (by rw [limit_cardinal]; exact aleph0_lt_continuum)
  obtain ⟨i⟩ := Cardinal.eq.mp (show #s = #t by
    rw [← hcs, ← hct, mk_complex, limit_cardinal])
  let R := Algebra.adjoin A (Set.range (Subtype.val : s → ℂ))
  let S := Algebra.adjoin A (Set.range (Subtype.val : t → L))
  let : IsAlgClosure R ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let : IsAlgClosure S L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let f : R ≃ₐ[A] S := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv A i).trans
    ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ L f.toRingEquiv, fun a => ?_⟩
  exact (IsAlgClosure.equivOfEquiv_algebraMap ℂ L f.toRingEquiv (algebraMap A R a)).trans
    (congrArg (algebraMap S L) (f.commutes a))

def pull {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (v : AbsoluteValue L ℝ≥0) :
    AbsoluteValue K ℝ≥0 where
  toFun x := v (e x)
  map_mul' := by intros; rw [map_mul, map_mul]
  nonneg' := fun _ => zero_le
  eq_zero' := fun x => by rw [v.eq_zero, map_eq_zero_iff e e.injective]
  add_le' := fun x y => by rw [map_add]; exact v.add_le _ _

theorem pull_spherical {K L : Type} [Field K] [Field L] (e : K ≃+* L)
    {v : AbsoluteValue L ℝ≥0} (hv : HasSphericalCompleteness v) :
    HasSphericalCompleteness (pull e v) := by
  intro I c r h
  obtain ⟨a, ha⟩ := hv (e ∘ c) r (by
    intro i j
    simpa only [Function.comp_apply, ← map_sub] using
      (show v (e (c i - c j)) ≤ _ from h i j))
  refine ⟨e.symm a, fun i => ?_⟩
  change v (e (e.symm a - c i)) ≤ _
  rw [map_sub, e.apply_symm_apply]
  exact ha i

theorem complex_spherical (A : Type) [Field A] [Countable A] [Algebra A ℂ]
    (hw : IsNonarchimedean w) {u : ℂ} (hu : 1 < w u) :
    ∃ v : AbsoluteValue ℂ ℝ≥0, (∀ a : A, v (algebraMap A ℂ a) = w (algebraMap A ℂ a)) ∧
      IsNonarchimedean v ∧ HasSphericalCompleteness v ∧ Function.Surjective v := by
  let T := hyperfilter ℕ
  have ht : Tendsto id (T : Filter ℕ) atTop := Nat.hyperfilter_le_atTop
  obtain ⟨e, he⟩ := complex_equiv T w A
  refine ⟨pull e (absolute T hw), fun a => ?_, ?_, pull_spherical e (spherical ht hw),
    (surjective hu ht hw).comp e.surjective⟩
  · change absolute T hw (e _) = _
    rw [he, abs_incl]
  · intro x y
    change absolute T hw (e (x+y)) ≤ max (absolute T hw (e x)) (absolute T hw (e y))
    rw [map_add]
    exact nonarchimedean T hw _ _

end CatLib.Frobenius.UltraLimit
