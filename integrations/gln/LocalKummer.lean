/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:44:54 +08:00
-/
import integrations.gln.FinitePlaces
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.ValuationPullback
import AnabelianGeometry.Foundations.GaloisCohomology.UnramifiedKummerTheory.InertiaFixedRoot
import AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.InertiaGroup
import AnabelianGeometry.Foundations.Valuations.Inertia.InertiaClosed

/-! # Detecting a transverse branch by local Kummer theory

A simple zero in the parameter on the affine line is detected by
local inertia on every root of prime degree away from the characteristic.
We use the fixed-root valuation theorem over the function field.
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

open RatFuncLinearPrimes

variable {k K : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  {t ℓ : ℕ} {v : B.HPlace k K} {w : ValuationSubring (Cl K)}

theorem moves_root [CharP K t] (ht : t.Prime) (hK : B.IsFunField k K) (hw : below w = v.val)
    {b : K} (nz : b ≠ 0) (u : B.IsUnif v b) (hℓ : 1 < ℓ) (d : ¬t ∣ ℓ)
    {γ : Cl K} (e : γ^ℓ = algebraMap K _ b) : ∃ g : GK K, InertAt g w ∧ g γ ≠ γ := by
  by_contra! fix
  have nt : w ≠ ⊤ := by
    rintro rfl
    apply v.property.2
    rw [← hw]
    rfl
  obtain ⟨x,hx,eq⟩ := exists_valuation_eq_pow_of_inertia_fixes ht hK w nt nz ℓ d γ e fix
  have e₀ : (below w).valuation b = (below w).valuation (x^ℓ) := by
    rw [le_antisymm_iff,below,valuation_comap_le_iff₃,valuation_comap_le_iff₃,map_pow,map_pow,eq]
    exact ⟨le_rfl,le_rfl⟩
  rw [hw,map_pow] at e₀
  have lt := u.1
  rw [e₀,pow_lt_one_iff_of_nonneg zero_le (by omega)] at lt
  have le := u.2 _ lt
  rw [e₀,← Nat.sub_add_cancel (show 1 ≤ ℓ by omega),pow_succ] at le
  exact (mul_lt_of_lt_one_left (v.val.valuation.pos_iff.mpr hx)
    (pow_lt_one₀ zero_le lt (by omega : ℓ-1 ≠ 0))).not_ge le

def poly (k : Type) [Field k] : k[X] →+* Cl (RatFunc k) :=
  (algebraMap (RatFunc k) _).comp (algebraMap k[X] _)

def origin (k : Type) [Field k] : Place k := pl (some (ue (0:k)))

omit [Finite k] in
theorem origin_degree : (origin k).deg = 1 := deg_pl_ue_eq_one _

theorem collision_moves [CharP k t] (ht : t.Prime) {W : ValuationSubring (Cl (RatFunc k))}
    (hw : below W = (origin k).val) {c : k} (nz : c ≠ 0) (hℓ : ℓ.Prime) (d : ¬t ∣ ℓ)
    {γ : Cl (RatFunc k)} (e : γ^ℓ = poly k (C c * X)) :
    ∃ g : GK (RatFunc k), InertAt g W ∧ g γ ≠ γ := by
  apply moves_root ht (ratFunc_isFunField k) hw _ _ hℓ.one_lt d
    (show γ^ℓ = algebraMap (RatFunc k) _ (algebraMap k[X] (RatFunc k) (C c * X)) from e)
  · exact (map_ne_zero_iff _ (IsFractionRing.injective k[X] _)).mpr
      (mul_ne_zero (C_ne_zero.mpr nz) X_ne_zero)
  apply (isUnif_iff _ _).mpr
  rw [map_mul,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X,← RatFunc.algebraMap_eq_C,
    FiniteField.valuation_algebraMap_eq_one _ _ nz,one_mul]
  simpa using wv_ue_X_sub_C_self (0:k)

open Lean in
run_cmd do
  for name in [``moves_root, ``origin_degree, ``collision_moves] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Line
