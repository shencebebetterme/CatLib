/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:03:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairArithmetic

/-! # A finite test for a nonconstant pair

For X and Y the two squared FP dimensions, the coefficient of x in
x³ is (X² + Y²/n)/(X+Y), where n is the index of the complementary
formal codegree. Both character bounds constrain n.
-/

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

def cubeMultiplicity (x : I) : ℕ :=
  ∑ k : I, fusionMultiplicity ℂ x.rep x.rep k.rep * fusionMultiplicity ℂ k.rep x.rep x.rep

theorem cube_identity {x y : I} (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (sd : x.rep ≅ x.repᘁ) :
    (f x ^ 2 + f y ^ 2) * cubeMultiplicity x =
      (f x ^ 2)^2 + f y ^ 2 * pairEigenvalue x y := by
  have val : (cubeMultiplicity x : ℝ) = ∑ k, N x x k * N k x x := by
    simp [cubeMultiplicity,N]
  have sqx : (f x ^ 2)^2 = f x ^ 2 * ∑ k, N x x k * f k := by rw [row]; ring
  rw [val,sqx,pairEigenvalue,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases z : N x x i = 0
  · simp [z]
  have occ : (B).Occurs i x x := by
    rw [occurs,N,SelfDualSphericalization.fusionMultiplicity_swap_outer _ _ _ sd]
    exact z
  have hi : i ∈ (B).upperCentralSeries 1 := by
    apply ((B).universalDegree_eq_one_iff (fusionBasedRingData_isFusion ℂ).2 i).mp
    change (γ).degree i = 1
    apply mul_right_cancel (b := (γ).degree x)
    rw [← (γ).mul_degree i x x occ,one_mul]
  have h := pair_row x y ne pair i hi
  have hy := (pos y).ne'
  rw [evenRow,show f y ^ 2 * (N x x i * (N i x x - f x / f y * N i x y)) =
      N x x i * (f y ^ 2 * N i x x - f x * f y * N i x y) by field_simp]
  linear_combination -f x * N x x i * h

/-- All possible indices for a failure, computed solely from squared dimensions. -/
def pairIndices (X Y : ℕ) : Finset ℕ :=
  (Nat.gcd X Y).divisors.filter fun n =>
    1 < n ∧ X ≤ n * Y ∧ Y ≤ n * X ∧ X + Y ∣ X^2 + Y * (Y / n)

theorem pair_index_of_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : SimpleClass C} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (odd : (γ).degree x ≠ 1) (ne : x ≠ y) (pair : piece C 1 x = {x,y}) (sd : x.rep ≅ x.repᘁ)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) (X Y : ℕ)
    (hx : f x ^ 2 = X) (hy : f y ^ 2 = Y)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ n ∈ pairIndices X Y, f y ^ 2 / pairEigenvalue x y = n ∧
      pairEigenvalue x y = ↑(Y / n) ∧
      (X + Y) * cubeMultiplicity x = X^2 + Y * (Y / n) := by
  obtain ⟨n,hn,dx,dy,en,ee⟩ := eigenvalue_index two odd ne pair sd weak X Y hx hy
  have cube := cube_identity ne pair sd
  rw [hx,hy,ee] at cube
  have eq : (X+Y) * cubeMultiplicity x = X^2 + Y * (Y / n) := by exact_mod_cast cube
  obtain ⟨b₁,b₂⟩ := pair_bounds two odd ne pair sd
  have he := eigenvalue_pos two odd ne pair sd
  have px := pos x
  have py := pos y
  have e := Real.sq_sqrt he.le
  have a : X ≤ n*Y := by
    have h := pow_le_pow_left₀ (mul_nonneg (div_pos px py).le (Real.sqrt_nonneg _)) b₂ 2
    rw [mul_pow,div_pow,e] at h
    have t : (X : ℝ) ≤ n*(Y : ℝ) := by
      rw [← hx,← hy,← en]
      field_simp at h ⊢
      linarith
    exact_mod_cast t
  have b : Y ≤ n*X := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) b₁ 2
    rw [e] at h
    have t : (Y : ℝ) ≤ n*(X : ℝ) := by
      rw [← hx,← hy,← en]
      field_simp
      linarith
    exact_mod_cast t
  have lo : 1 < n := by
    by_contra! l
    have one : n = 1 := by omega
    rw [one,one_mul] at a b
    have pu := pseudoUnitary_of_weaklyIntegral weak
    apply fail
    apply of_graded_ratio s ne pair
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [mul_pow,div_pow,← norm_eq C s,← norm_eq C s,squaredNorm_eq_fpDim_sq pu,
      squaredNorm_eq_fpDim_sq pu,← Complex.ofReal_pow,← Complex.ofReal_pow,
      show fusionFPDim ℂ y.rep ^ 2 = fusionFPDim ℂ x.rep ^ 2 from
        hy.trans ((congrArg Nat.cast (le_antisymm b a)).trans hx.symm),
      div_self (by exact_mod_cast (pow_ne_zero 2 px.ne' : f x ^ 2 ≠ 0)),mul_one]
    exact (isIntegral_natCast _).pow _
  have nz : X ≠ 0 := by exact_mod_cast (hx ▸ (sq_pos_of_pos px).ne' : (X : ℝ) ≠ 0)
  exact ⟨n,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd dx dy,
    (Nat.gcd_pos_of_pos_left Y (Nat.pos_of_ne_zero nz)).ne'⟩,lo,a,b,_,eq.symm⟩,en,ee,eq⟩

end Perron
end CatLib.Frobenius.Tower
