/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:02:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairCodegree
public import CatLib.FusionCategory.Dimension.CodegreeDNumber
public import CatLib.FusionRing.Grading.WeakIntegralGrading

/-! # Arithmetic restrictions on the complementary eigenvalue -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ

namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C

theorem rational_ratio (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    {x y : I} (mem : y ∈ piece C 1 x) : ∃ q : ℚ, f x / f y = q := by
  obtain ⟨z,hz⟩ := weak
  obtain ⟨D⟩ := (B).exists_dimension_grading (fusionBasedRingData_isFusion ℂ).2
    ⟨z,(fusionGlobalFPDim_eq_basedRing ℂ).symm.trans hz⟩
  rw [first_piece] at mem
  have eq : D.grading.degree y = D.grading.degree x := by
    rw [← D.grading.lift_degree _ y,← D.grading.lift_degree _ x]
    exact congrArg (D.grading.lift _) (show (γ).degree y = (γ).degree x from mem)
  obtain ⟨a,_,ha⟩ := D.multiple x
  obtain ⟨b,_,hb⟩ := D.multiple y
  rw [eq] at hb
  have hn := D.positive (D.grading.degree x)
  refine ⟨(a : ℚ) / b,?_⟩
  simp only [f,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  change (B).fpDim ((B).basis x) / (B).fpDim ((B).basis y) = _
  rw [ha,hb,mul_div_mul_right _ _ (by positivity),Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]

theorem rational_eigenvalue {x y : I} (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (pair : piece C 1 x = {x,y}) : ∃ q : ℚ, pairEigenvalue x y = q := by
  obtain ⟨r,hr⟩ := rational_ratio weak (x := x) (y := y) (by rw [pair]; simp)
  let m (a b c : I) := fusionMultiplicity ℂ a.rep b.rep c.rep
  exact ⟨∑ k, (m x x k : ℚ) * (m k x x - r * m k x y),by
    simp [pairEigenvalue,evenRow,hr,N,m]⟩

theorem integral_nat {a : ℝ} (pos : 0 < a) (rat : ∃ q : ℚ, a = q)
    (int : IsIntegral ℤ (a : ℂ)) : ∃ n : ℕ, 0 < n ∧ a = n := by
  obtain ⟨q,rfl⟩ := rat
  have hq : IsIntegral ℤ q := (isIntegral_algebraMap_iff («B» := ℂ)).mp (by simpa using int)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (m : ℚ) = q at hm
  rw [← hm,Rat.cast_intCast] at pos ⊢
  have hp : 0 < m := by exact_mod_cast pos
  exact ⟨m.toNat,by omega,by rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]⟩

theorem eigenvalue_index {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) (X Y : ℕ)
    (hx : f x ^ 2 = X) (hy : f y ^ 2 = Y) :
    ∃ n : ℕ, 0 < n ∧ n ∣ X ∧ n ∣ Y ∧
      f y ^ 2 / pairEigenvalue x y = n ∧ pairEigenvalue x y = ↑(Y / n) := by
  let e := pairEigenvalue x y
  have he : 0 < e := eigenvalue_pos two odd ne pair sd
  have hy' := pos y
  have hx' := pos x
  obtain ⟨r,hr⟩ := rational_eigenvalue weak pair
  obtain ⟨q,hq⟩ := rational_ratio weak (x := x) (y := y) (by rw [pair]; simp)
  obtain ⟨n,hn,en⟩ := integral_nat (a := f y ^ 2 / e) (by positivity)
    ⟨(Y : ℚ)/r,by simp [e,hy,hr]⟩ (pair_index_integral two odd ne pair sd weak)
  obtain ⟨χ,vx,vy,_⟩ := pair_character two odd ne pair sd
  have ix := (grothendieck_character_isIntegral χ (GrothendieckRing.of x.rep)).pow 2
  have iy := (grothendieck_character_isIntegral χ (GrothendieckRing.of y.rep)).pow 2
  rw [vx,← Complex.ofReal_pow,Real.sq_sqrt he.le] at ix
  rw [vy,← Complex.ofReal_pow,mul_pow,neg_sq,Real.sq_sqrt he.le] at iy
  obtain ⟨b,_,eb⟩ := integral_nat he ⟨r,hr⟩ ix
  obtain ⟨a,_,ea⟩ := integral_nat (a := (f x / f y)^2 * e) (by positivity)
    ⟨q^2*r,by simp [e,hq,hr]⟩ iy
  have nx : X = n*a := by
    have eq : (X : ℝ) = n*(a : ℝ) := by rw [← hx,← en,← ea]; field_simp
    exact_mod_cast eq
  have ny : Y = n*b := by
    have eq : (Y : ℝ) = n*(b : ℝ) := by rw [← hy,← en,← eb]; field_simp
    exact_mod_cast eq
  exact ⟨n,hn,⟨a,nx⟩,⟨b,ny⟩,en,by rw [ny,Nat.mul_div_cancel_left _ hn]; exact eb⟩

end Perron
end CatLib.Frobenius.Tower
