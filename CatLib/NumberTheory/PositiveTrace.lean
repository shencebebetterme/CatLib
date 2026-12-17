/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:29:48 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Norm.Transitivity

/-! # Mean of the conjugates of a totally positive algebraic integer -/
@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField Polynomial
open scoped Classical IntermediateField

/-- The sum of the real conjugates of a totally positive algebraic integer
is at least the number of embeddings, counted in any finite overfield. -/
theorem card_le_sum_positive_embeddings (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (x : K) (ix : IsIntegral ℤ (x:ℂ))
    (pos : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℝ, 0<r ∧ σ (x:ℂ)=(r:ℂ)) :
    (Fintype.card (K →ₐ[ℚ] ℂ):ℝ) ≤ ∑ f : K →ₐ[ℚ] ℂ,(f x).re := by
  have root : aeval x (minpoly ℤ (x:ℂ))=0 := by
    apply (algebraMap K ℂ).injective
    rw [map_zero,←aeval_algebraMap_apply]
    exact minpoly.aeval ℤ (x:ℂ)
  have vals (f : K →ₐ[ℚ] ℂ) : ∃ r : ℝ, 0<r ∧ f x=(r:ℂ) := by
    have hz : aeval (f x) (minpoly ℤ (x:ℂ))=0 := by
      change aeval ((f.restrictScalars ℤ) x) _ = 0
      rw [aeval_algHom_apply (f.restrictScalars ℤ),root,map_zero]
    obtain ⟨σ,hσ⟩ := exists_complex_lift_of_minpoly_root ix hz
    simpa only [hσ] using pos σ
  choose r rp hr using vals
  have integral : IsIntegral ℤ x := (isIntegral_algebraMap_iff (B:=ℂ)).mp ix
  obtain ⟨z,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ integral)
  have prod : (∏ f,r f)=(z:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod]
    simp only [←hr,←Algebra.norm_eq_prod_embeddings ℚ ℂ,←hn]
    norm_cast
  have zp : 0<z := by exact_mod_cast (Finset.prod_pos (s:=Finset.univ) (fun i _ => rp i)).trans_eq prod
  have one : (1:ℝ)≤∏ f,r f := by rw [prod]; exact_mod_cast (show 1≤z by omega)
  have log := Real.log_nonneg one
  rw [Real.log_prod (fun i _ => (rp i).ne')] at log
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Real.log_le_sub_one_of_pos (rp i))
  simp only [hr,Complex.ofReal_re,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at le ⊢
  linarith

/-- Rationally weighted totally positive algebraic integers have average
at least one whenever their weighted sum is rational. -/
theorem rational_weighted_positive_pair (x y : ℂ) (ix : IsIntegral ℤ x) (iy : IsIntegral ℤ y)
    (px : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℝ, 0<r ∧ σ x=(r:ℂ))
    (py : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℝ, 0<r ∧ σ y=(r:ℂ))
    (a b t : ℚ) (ha : 0<a) (hb : 0<b) (eq : (a:ℂ)*x+(b:ℂ)*y=(t:ℂ)) : a+b≤t := by
  let K := ℚ⟮x⟯
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional (ix.tower_top (A:=ℚ))
  let u : K := AdjoinSimple.gen ℚ x
  let v : K := ((t:K)-a*u)/b
  have bv : (v:ℂ)=y := by
    change ((t:ℂ)-a*x)/b=y
    apply (div_eq_iff (by exact_mod_cast hb.ne')).mpr
    linear_combination -eq
  have hx := card_le_sum_positive_embeddings K u ix px
  have hy := card_le_sum_positive_embeddings K v (bv ▸ iy) (bv ▸ py)
  have sum (f : K →ₐ[ℚ] ℂ) : (a:ℝ)*(f u).re+(b:ℝ)*(f v).re=t := by
    have eqK : (a:K)*u+b*v=t := by dsimp [v];field_simp [show (b:K)≠0 by exact_mod_cast hb.ne'];ring
    have val := congrArg Complex.re (congrArg f eqK)
    simpa [Complex.mul_re] using val
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => sum i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  have npos : (0:ℝ)<Fintype.card (K →ₐ[ℚ] ℂ) := by exact_mod_cast Fintype.card_pos
  have h := mul_le_mul_of_nonneg_left hx (show (0:ℝ)≤a by exact_mod_cast ha.le)
  have h' := mul_le_mul_of_nonneg_left hy (show (0:ℝ)≤b by exact_mod_cast hb.le)
  have result : (a:ℝ)+b≤t := (le_of_mul_le_mul_left (show _ ≤ _ by nlinarith only [h,h',total]) npos)
  exact_mod_cast result

end CatLib
