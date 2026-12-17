/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:49:23 +08:00
-/
module

public import CatLib.NumberTheory.FinitePlaceTest
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Cardinality

/-! # Extending finite places of number fields to ℂ

Embed ℂ, as an abstract field over the given number field, into the algebraic
closure of its completion. Pull back the spectral norm along this embedding.
This provides an extension for each finite place used to test integrality.
-/

public section
namespace CatLib.Frobenius

open NumberField Cardinal
open scoped NNReal

/-- Choose an injection between transcendence bases, then extend through the
algebraic part using algebraic closedness. -/
private theorem lift_complex (K : IntermediateField ℚ ℂ) [NumberField K]
    (F : Type) [Field F] [IsAlgClosed F] [Algebra K F] (big : 𝔠 ≤ #F) :
    Nonempty (ℂ →ₐ[K] F) := by
  let e := (Module.finBasis ℚ K).equivFun.toEquiv
  have : Countable K := e.injective.countable
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K F
  have ht' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    mk_le_aleph0 (aleph0_lt_continuum.trans_le big)
  have hb : #s ≤ #t := (mk_subtype_le _).trans (mk_complex.le.trans (big.trans ht'.le))
  obtain ⟨i⟩ := hb
  have hti := ht.1.comp i i.injective
  let R := IntermediateField.adjoin K (Set.range (Subtype.val : s → ℂ))
  let f : R →ₐ[K] F := (IntermediateField.val _).comp
    (hs.1.aevalEquivField.symm.trans hti.aevalEquivField).toAlgHom
  let : Algebra R F := f.toAlgebra
  let : Algebra.IsAlgebraic R ℂ := hs.isAlgebraic_field
  let g : ℂ →ₐ[R] F := IsAlgClosed.lift
  exact ⟨⟨g.toRingHom, fun a => (g.commutes (algebraMap K R a)).trans (f.commutes a)⟩⟩

/-- Every finite place of a number field inside ℂ extends to a real-valued
absolute value on ℂ, with the same normalization on the number field. -/
theorem exists_absoluteValue_of_finitePlace (K : IntermediateField ℚ ℂ) [NumberField K]
    (v : FinitePlace K) : ∃ w : AbsoluteValue ℂ ℝ≥0, ∀ a : K, (w (a : ℂ) : ℝ) = v a := by
  let L := v.maximalIdeal.adicCompletion K
  let := Valued.toNontriviallyNormedField L (WithZero (Multiplicative ℤ))
  let F := AlgebraicClosure L
  let := spectralNorm.normedField L F
  have big : 𝔠 ≤ #F := (continuum_le_cardinal_of_nontriviallyNormedField L).trans
    (Cardinal.mk_le_of_injective (algebraMap L F).injective)
  obtain ⟨g⟩ := lift_complex K F big
  let w : AbsoluteValue ℂ ℝ≥0 := {
    toFun := fun z => ‖g z‖₊
    map_mul' := fun x y => by rw [map_mul, nnnorm_mul]
    nonneg' := fun _ => bot_le
    eq_zero' := fun x => by rw [nnnorm_eq_zero, map_eq_zero_iff g g.injective]
    add_le' := fun x y => by
      rw [map_add]
      exact nnnorm_add_le _ _ }
  refine ⟨w, fun a => ?_⟩
  change ‖g (algebraMap K ℂ a)‖ = _
  rw [g.commutes, IsScalarTower.algebraMap_apply K L F]
  exact (spectralNorm_extends (L := F) (algebraMap K L a)).trans (FinitePlace.norm_embedding_eq v a)

/-- Bounds on every extension of every finite place detect algebraic integers. -/
theorem isIntegral_of_all_extensions {x : ℂ} (hx : IsAlgebraic ℚ x)
    (h : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (v : FinitePlace K)
      (w : AbsoluteValue ℂ ℝ≥0), (∀ a : K, (w (a : ℂ) : ℝ) = v a) → w x ≤ 1) :
    IsIntegral ℤ x := by
  apply isIntegral_of_local_tests hx
  intro K _ v
  obtain ⟨w, hw⟩ := exists_absoluteValue_of_finitePlace K v
  refine ⟨w, ?_, h K v w hw⟩
  intro a ha
  rw [← hw]
  exact_mod_cast ha

/-- Positive powers of values of any extension of a finite place of a number
field are dense. Take roots of a nonzero element of the prime ideal, then
use integer powers to land in the desired interval. -/
theorem exists_pow_between_of_finitePlace {K : IntermediateField ℚ ℂ} [NumberField K]
    (v : FinitePlace K) (w : AbsoluteValue ℂ ℝ≥0)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a) (m : ℕ) (hm : 0 < m)
    {A R : ℝ≥0} (h : A < R) : ∃ a : ℂ, A < w a ^ m ∧ w a ^ m ≤ R := by
  obtain ⟨b, hb, hb₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  let z := algebraMap (𝓞 K) K b
  have hz₀ : 0 < w (z : ℂ) := by
    rw [← NNReal.coe_pos, hw, FinitePlace.pos_iff]
    exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hb₀
  have hz : w (z : ℂ) < 1 := by
    rw [← NNReal.coe_lt_coe, hw, NNReal.coe_one, ← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal b).mpr hb
  have hR : 0 < R := bot_le.trans_lt h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hz₀ ((div_lt_one hR).mpr h)
  have hn₀ : 0 < n := Nat.pos_of_ne_zero fun e => by
    rw [e, pow_zero] at hn
    exact hn.not_ge hz.le
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) hn₀
  rw [← hc, map_pow] at hn hz
  have hc₁ : w c < 1 := lt_of_pow_lt_pow_left₀ n bot_le (by rwa [one_pow])
  have hc₂ := lt_of_pow_lt_pow_left₀ n bot_le hn
  obtain ⟨k, hk, hk'⟩ := exists_zpow_btwn_of_lt_mul ((div_lt_iff₀' hR).mp hc₂)
    hR (bot_le.trans_lt hc₂) hc₁
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ k) hm
  refine ⟨a, ?_⟩
  rw [← map_pow, ha, map_zpow₀]
  exact ⟨hk, hk'.le⟩

end CatLib.Frobenius
