/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:32:19 +08:00
-/
module

public import CatLib.Models.SlTwo.Fields.Sine

/-! # Global dimension and Hopf-link entries for SU(2) at arbitrary level -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {k : ℕ}


open Real

namespace Field

theorem multiple (K : IntermediateField ℚ ℂ) {x : ℝ} (p : sin x ≠ 0)
    (t : (cos x : ℂ) ∈ K) (n : ℕ) : ((sin (n*x) / sin x : ℝ) : ℂ) ∈ K := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [p]
  | more n a b =>
    have e : sin (((n+2 : ℕ) : ℝ)*x) = 2*sin (((n+1 : ℕ) : ℝ)*x)*cos x - sin (n*x) := by
      rw [Real.two_mul_sin_mul_cos]
      push_cast
      rw [show ((n : ℝ)+1)*x-x=n*x by ring,show ((n : ℝ)+1)*x+x=(n+2)*x by ring]
      ring
    have r := K.sub_mem (K.mul_mem (K.mul_mem (show (2 : ℂ) ∈ K by norm_num) b) t) a
    rw [e]
    convert r using 1
    push_cast
    ring

theorem half (k : ℕ) : realField (2*(k+2)) = ℚ⟮(cos (π / ((k : ℝ)+2)) : ℂ)⟯ := by
  unfold realField
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rw [show 2*π / (2*((k : ℝ)+2)) = π / (k+2) by field_simp]

theorem matrix_mem (i j : Weight k) : (sMatrix k i j : ℂ) ∈ realField (2*(k+2)) := by
  rw [sMatrix_def,sineMatrix_def,sineMatrix_def,half]
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,mul_one]
  rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr (by positivity)).ne']
  convert multiple _ (sin_pos k).ne' (mem_adjoin_simple_self ℚ _) ((i.val+1)*(j.val+1)) using 1
  push_cast
  ring_nf

theorem global (k : ℕ) :
    ℚ⟮(fusionGlobalFPDim (C := SU2 k) ℂ : ℂ)⟯ = realField (k+2) := by
  let x := π / ((k : ℝ)+2)
  have e : realField (k+2) = ℚ⟮((1-2*sin x^2 : ℝ) : ℂ)⟯ := by
    rw [realField,← Real.cos_two_mul_eq_one_sub]
    simp only [Nat.cast_add,Nat.cast_ofNat]
    rw [show 2*π/((k : ℝ)+2) = 2*x by unfold x; ring]
  rw [SU2.globalFPDim,e]
  let a : ℂ := k+2
  let b : ℂ := 2*(sin x : ℂ)^2
  have nz : a ≠ 0 := by unfold a; exact_mod_cast (show k+2 ≠ 0 by omega)
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow]
  change ℚ⟮a / b⟯ = ℚ⟮1 - b⟯
  have m (K : IntermediateField ℚ ℂ) : a ∈ K := K.add_mem (K.natCast_mem _) (by norm_num)
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · let K := ℚ⟮1-b⟯
    exact K.div_mem (m _) (by simpa using K.sub_mem K.one_mem (mem_adjoin_simple_self ℚ (1-b)))
  · let K := ℚ⟮a/b⟯
    apply K.sub_mem K.one_mem
    have h := K.div_mem (m _) (mem_adjoin_simple_self ℚ (a/b))
    rwa [div_div_eq_mul_div,mul_div_cancel_left₀ _ nz] at h

end Field
end CatLib.SlTwo
