/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:03:28 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.DimensionCoordinates
public import Mathlib.Data.Nat.Factorization.Basic

/-! # Norm divisibility and the integral span of simple dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)

theorem square_lcm_dvd {a b n : ℕ} (hn : 0 < n) (u : a^2 ∣ n) (v : b^2 ∣ n) :
    (Nat.lcm a b)^2 ∣ n := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans u)
  have hb : b ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans v)
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Nat.lcm_ne_zero ha hb)) hn.ne',
    Nat.factorization_pow,Nat.factorization_lcm ha hb]
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 ha) hn.ne',Nat.factorization_pow] at u
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hb) hn.ne',Nat.factorization_pow] at v
  intro p
  specialize u p
  specialize v p
  simp only [Finsupp.smul_apply,Finsupp.sup_apply,smul_eq_mul] at *
  omega

namespace Frame
variable (S : Frame C)

theorem norm_eq : (S.P.norm:ℂ) = (D:ℂ) * S.τ (D:ℂ) := by
  rw [S.bot,← S.top]
  exact_mod_cast S.P.product.symm

theorem norm_dvd (χ : R) {n : ℕ}
    (h : dualCodegree χ * S.τ (dualCodegree χ) = n) : n ∣ S.P.norm := by
  have mem : dualCodegree χ ∈ K := ordinaryCodegree_conjugate_mem_dimensionField χ .refl
  obtain ⟨_,q,_,hq⟩ := quadratic_trace_norm_integers (K) S.pair
    ((K).div_mem globalFPDim_mem_dimensionField mem) (S.pu.codegree_divides χ)
  have ne : dualCodegree χ ≠ 0 := fun e => (dualCodegree_positive χ).ne' (congrArg Complex.re e)
  have ne' : S.τ (dualCodegree χ) ≠ 0 := (map_ne_zero_iff S.τ S.τ.injective).mpr ne
  have w : (S.P.norm:ℂ) = n * (q:ℂ) := by
    rw [S.norm_eq,hq,map_div₀,← h]
    field_simp
  exact_mod_cast (show (n:ℤ) ∣ (S.P.norm:ℤ) from ⟨q,by exact_mod_cast w⟩)

theorem rational_norm_dvd (χ : R) {n : ℕ} (h : dualCodegree χ = n) : n^2 ∣ S.P.norm :=
  S.norm_dvd χ (by rw [h,map_natCast,Nat.cast_pow,pow_two])

/-- Restriction from the center puts the difference of the two
dimensions of every object in the integral span of the simple differences. -/
theorem object_coeff (X : C) :
    ∃ k : Nonunit C → ℤ, (fusionFPDim ℂ X:ℂ) - S.τ (fusionFPDim ℂ X:ℂ) =
      (∑ i, k i * S.coeff i.val : ℤ) * (Real.sqrt S.c:ℂ) := by
  let k (i : I) := (Module.finrank ℂ (i.rep ⟶ X):ℤ)
  refine ⟨fun i => k i.val,?_⟩
  have t (i : I) : (fusionFPDim ℂ i.rep:ℂ) - S.τ (fusionFPDim ℂ i.rep:ℂ) =
      (S.coeff i:ℂ) * (Real.sqrt S.c:ℂ) := by
    rw [← S.value_eq]
    exact_mod_cast S.coeff_eq i
  have e := Fintype.sum_eq_add_sum_subtype_ne (fun i => k i*S.coeff i) (o)
  simp only [S.coeff_unit,mul_zero,zero_add] at e
  rw [← e,fusionFPDim_sum_simples ℂ X]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,map_sum,map_mul,
    map_natCast,← Finset.sum_sub_distrib,Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub,t]
  simp [k,mul_assoc]

theorem coeff_span {χ ψ : R} (a : dualCodegree χ = 4) (b : dualCodegree ψ = 5) :
    ∃ k : Nonunit C → ℤ, (S.P.coeff:ℤ) = 20 * ∑ i, k i * S.coeff i.val := by
  obtain ⟨X,hX⟩ := S.pu.codegree_object χ
  obtain ⟨Y,hY⟩ := S.pu.codegree_object ψ
  obtain ⟨k,hk⟩ := S.object_coeff X
  obtain ⟨l,hl⟩ := S.object_coeff Y
  rw [hX,a,map_div₀,map_ofNat] at hk
  rw [hY,b,map_div₀,map_ofNat] at hl
  have t : (D:ℂ) - S.τ (D:ℂ) = (S.P.coeff:ℂ) * (Real.sqrt S.c:ℂ) := by
    rw [S.bot,← S.top]
    exact_mod_cast S.P.difference
  refine ⟨fun i => k i - l i,?_⟩
  simp only [sub_mul,Finset.sum_sub_distrib]
  have ne := S.radical_ne
  suffices (S.P.coeff:ℂ) = 20 *
      ((∑ i, k i * S.coeff i.val : ℤ) - (∑ i, l i * S.coeff i.val : ℤ) : ℂ) by
    exact_mod_cast this
  apply mul_right_cancel₀ ne
  linear_combination 20*hk - 20*hl - t

end Frame

end CatLib.RankFive.Quadratic
