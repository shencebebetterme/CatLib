/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Dimension.FPDimIntegrality
public import CatLib.FusionRing.BasedRingPowers

/-! # Dimension-one basis vectors and the canonical regular element of a fusion ring -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace CatLib.BasedRingData
variable {ι A : Type*} [Ring A] [Fintype ι] (B : BasedRingData ι A)

theorem fpDim_dual (i : ι) : B.fpDim (B.basis (B.dual i)) = B.fpDim (B.basis i) := by
  simpa [B.anti_basis] using B.fpDim_anti B.anti B.dual B.anti_basis (B.basis i)

/-- A nonnegative element of a fusion ring with zero Frobenius–Perron dimension is zero. -/
theorem eq_zero_of_fpDim_zero (hu : B.IsUnital) {a : A} (hn : ∀ i, 0 ≤ B.basis.repr a i)
    (hz : B.fpDim a = 0) : a = 0 := by
  have hs : ∑ i, (B.basis.repr a i : ℝ) * B.fpDim (B.basis i) = 0 := by
    conv at hz => lhs; rw [← B.basis.sum_repr a]
    rw [map_sum] at hz
    simp_rw [LinearMap.map_smul] at hz
    simpa only [zsmul_eq_mul] using hz
  have hp := B.fpDim_basis_pos hu (B.isTransitive_of_unital hu)
  apply B.basis.repr.injective
  ext i
  have single := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (by exact_mod_cast hn j) (hp j).le)).mp hs i (mem_univ i)
  rw [map_zero, Finsupp.zero_apply]
  exact_mod_cast (mul_eq_zero.mp single).resolve_right (hp i).ne'

/-- EGNO 3.3.10. A basis vector of dimension one is a unit with its specified
dual as a two-sided inverse. -/
theorem basis_mul_dual_eq_one_of_fpDim_eq_one (hu : B.IsUnital) (i : ι) (hi : B.fpDim (B.basis i) = 1) :
    B.basis i * B.basis (B.dual i) = 1 ∧ B.basis (B.dual i) * B.basis i = 1 := by
  obtain ⟨u, hu⟩ := hu
  let f := B.fpDimRingHom ⟨u, hu⟩ (B.isTransitive_of_unital ⟨u, hu⟩)
  have left (j : ι) (hj : B.fpDim (B.basis j) = 1) : B.basis (B.dual j) * B.basis j = 1 := by
    let x := B.basis (B.dual j) * B.basis j
    have unitCoeff : B.basis.repr x u = 1 := by
      simpa [x, B.tau_eq_unit_coord hu, Module.Basis.coord_apply] using B.tau_mul (B.dual j) j
    apply sub_eq_zero.mp
    apply B.eq_zero_of_fpDim_zero ⟨u, hu⟩
    · intro k
      change 0 ≤ B.basis.repr (x - 1) k
      rw [map_sub, Finsupp.sub_apply, ← hu, Module.Basis.repr_self]
      by_cases hk : u = k
      · subst k; simp [unitCoeff]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hk), sub_zero]
        exact B.mul_nonneg _ _ _
    · change f (x - 1) = 0
      rw [map_sub, map_one, show x = _ from rfl, map_mul]
      change B.fpDim (B.basis (B.dual j)) * B.fpDim (B.basis j) - 1 = 0
      rw [B.fpDim_dual, hj, one_mul, sub_self]
  exact ⟨by simpa only [B.dual_involutive i] using left (B.dual i) ((B.fpDim_dual i).trans hi), left i hi⟩

/-- EGNO 3.3.11. Taking the dimension itself at each basis index gives the
canonical two-sided regular vector. -/
theorem fpDim_isRegularElement (hu : B.IsUnital) :
    B.IsRegularElement (fun i => B.fpDim (B.basis i)) := by
  obtain ⟨v, pos, reg, _⟩ := B.exists_unique_complex_regular hu (B.isTransitive_of_unital hu)
  obtain ⟨u, hu⟩ := hu
  have unitCoeff (i j) : B.basis.repr (B.basis i * B.basis j) u = if i = B.dual j then 1 else 0 := by
    simpa [B.tau_eq_unit_coord hu, Module.Basis.coord_apply] using B.tau_mul i j
  have scale (j : ι) : v j = B.fpDim (B.basis j) * v u := by
    have eq := (reg.2 (B.basis (B.dual j)) u).1
    simp only [unitCoeff, B.dual.injective.eq_iff, Int.cast_ite, Int.cast_zero, Int.cast_one,
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, B.fpDim_dual] at eq
    exact eq
  constructor
  · intro hz
    have one := congrFun hz u
    let f := B.fpDimRingHom ⟨u, hu⟩ (B.isTransitive_of_unital ⟨u, hu⟩)
    have h1 : B.fpDim 1 = 1 := f.map_one
    simp [hu, h1] at one
  · intro a i
    obtain ⟨el, er⟩ := reg.2 a i
    generalize hc : v u = c at scale
    have hn : c ≠ 0 := hc ▸ (pos u).ne'
    simp_rw [scale, ← mul_assoc] at el er
    rw [← sum_mul] at el er
    exact ⟨mul_right_cancel₀ hn el, mul_right_cancel₀ hn er⟩

end CatLib.BasedRingData
