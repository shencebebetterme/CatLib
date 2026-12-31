/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:12:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RationalResidue
public import CatLib.FusionCategory.Frobenius.CompletedPlace

/-! # The restriction of an isometric Frobenius lift to the algebraic numbers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable {p : ℕ} [Fact p.Prime]
open scoped NNReal

namespace LocalPlace

def normVal (f : k →+* ℂ_[p]) : Valuation k ℝ≥0 where
  toFun x := ‖f x‖₊
  map_one' := by simp
  map_zero' := by simp
  map_mul' _ _ := by simp [nnnorm_mul]
  map_add_le_max' x y := by
    change ‖f (x+y)‖₊ ≤ max ‖f x‖₊ ‖f y‖₊
    rw [map_add]
    exact PadicComplex.isNonarchimedean p _ _

theorem cofinal (f : k →+* ℂ_[p]) : Cofinal (normVal f).valuationSubring := by
  intro x h r u
  let v := normVal f
  have c := v.isEquiv_valuation_valuationSubring
  obtain ⟨n,w⟩ := exists_pow_lt_of_lt_one (v.pos_iff.mpr u) (c.lt_one_iff_lt_one.mpr h)
  exact ⟨n,by rw [← map_pow,← c.lt_iff_lt,map_pow]; exact w⟩

theorem char (f : k →+* ℂ_[p]) : CharP (ResidueField (normVal f).valuationSubring) p := by
  let v := normVal f
  let W := v.valuationSubring
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (residue W),residue_eq_zero_iff,W.valuation_lt_one_iff,
    ← v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
  change ‖f (W.subtype (p : W))‖₊ < 1
  rw [map_natCast,map_natCast]
  change ‖(p : ℂ_[p])‖ < (1 : ℝ)
  rw [← PadicComplex.coe_natCast,PadicComplex.norm_extends,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends,Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Fact p.Prime] in
theorem restrict [CharZero k] [Normal ℚ k] (j : k →+* ℂ) (τ : RingAut ℂ) :
    ∃ σ : Gal(k/ℚ), ∀ x, j (σ x) = τ (j x) := by
  let _ := j.toAlgebra
  have : IsScalarTower ℚ k ℂ := IsScalarTower.of_algebraMap_eq fun x =>
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ ℂ)
      ((algebraMap k ℂ).comp (algebraMap ℚ k))) x
  let a : Gal(ℂ/ℚ) := AlgEquiv.ofRingEquiv (f := τ) τ.toRingHom.toRatAlgHom.commutes
  exact ⟨a.restrictNormal k,a.restrictNormal_commutes k⟩

theorem frobenius [CharZero k] [Normal ℚ k] (j : k →+* ℂ) (ι : ℂ ≃+* ℂ_[p])
    (τ : RingAut ℂ) (i : ∀ x, ‖ι (τ x)‖ = ‖ι x‖)
    (h : ∀ x, ‖ι x‖ ≤ 1 → ‖ι (τ x - x^p)‖ < 1) :
    ∃ (V : ValuationSubring k) (σ : Gal(k/ℚ)), Cofinal V ∧ CharP (ResidueField V) p ∧
      AtCusp V p σ.toRingEquiv := by
  let f := ι.toRingHom.comp j
  obtain ⟨σ,e⟩ := restrict j τ
  refine ⟨_,σ,cofinal f,char f,fun v => ?_,fun v a => ?_⟩
  · change ‖ι (j (σ v))‖ ≤ (1 : ℝ) ↔ ‖ι (j v)‖ ≤ (1 : ℝ)
    rw [e,i]
  rw [← (normVal f).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]
  change ‖ι (j (σ v - v^p))‖ < (1 : ℝ)
  rw [map_sub j,map_pow j,e]
  exact h _ a

end LocalPlace

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
