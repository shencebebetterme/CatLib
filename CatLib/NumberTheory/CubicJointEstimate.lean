/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:53:23 +08:00
-/
module

public import CatLib.NumberTheory.CyclicCubicFourier
public import CatLib.NumberTheory.CubicConductorSeven
public import CatLib.NumberTheory.CongruenceProjection.Joint
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # The two Fourier bounds for a cubic field

Use the tests (1,0) and (2,1) in the simultaneous conductor inequality.
For odd conductors below 21 the cross term is strictly smaller because
the primitive character at two is a nontrivial cube root.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicCubic
open CongruenceProjection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem exact_joint {c : ℕ} (odd : Odd c) {z : ℂ} (cube : z^3 = 1) (ne : z ≠ 1) :
    jointNumerator c z 2 1 ^ 2 ≤ 3 := by
  have a : ‖(2:ℂ) + z‖^2 = 3 := by
    convert affine_norm cube ne 2 1 using 1 <;> norm_num
  have b : ‖(-1:ℂ) + z‖^2 = 3 := by
    convert affine_norm cube ne (-1) 1 using 1 <;> norm_num
  have q : -(2:ℂ) / 2 = -1 := by norm_num
  simp only [jointNumerator,ite_eq_left odd,mul_one,q,norm_one]
  rcases max_choice ‖(2:ℂ) + z‖ ‖(-1:ℂ) + z‖ with w|w <;> rw [w] <;>
    rcases max_choice _ (1:ℝ) with h|h <;> rw [h] <;> linarith

private theorem joint_le (c : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    jointNumerator c z 2 1 ≤ 3 := by
  unfold jointNumerator
  split
  · rw [mul_one,norm_one]
    refine max_le (max_le ?_ ?_) (by norm_num)
    · apply (norm_add_le _ _).trans
      norm_num
      linarith
    · apply (norm_add_le _ _).trans
      rw [norm_div,norm_neg]
      norm_num
      linarith
  · norm_num

/-- The numerical consequences depend only on whether the conductor
equals seven, lies between nine and twenty, or is at least 21. -/
theorem joint_estimates {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (even : χ.Even) (cube : ∀ u, (χ.toUnitHom u)^3 = 1) (moves : ∃ u, χ.toUnitHom u ≠ 1)
    {X Y : ℂ} (joint : ∀ l m : ℂ, Real.sqrt χ.conductor * ‖l*X + m*Y‖ ≤
      jointNumerator χ.conductor (χ.primitiveCharacter 2) l m) :
    7 * ‖X‖^2 ≤ 1 ∧ 7 * ‖2*X+Y‖^2 ≤ 3 ∧
    (χ.conductor ≠ 7 → 9 * ‖X‖^2 ≤ 1 ∧ (21 * ‖X‖^2 ≤ 1 ∨ 9 * ‖2*X+Y‖^2 ≤ 3)) := by
  let := NeZero.mk χ.conductor_ne_zero
  have hz : ‖χ.primitiveCharacter 2‖ ≤ 1 := χ.primitiveCharacter.norm_le_one _
  have cases := small_even_cubic_conductor χ even cube moves
  have sq (l m : ℂ) : χ.conductor * ‖l*X + m*Y‖^2 ≤
      jointNumerator χ.conductor (χ.primitiveCharacter 2) l m ^2 := by
    have h := pow_le_pow_left₀ (by positivity) (joint l m) 2
    rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have x : χ.conductor * ‖X‖^2 ≤ 1 := by
    have w := sq 1 0
    have y : jointNumerator χ.conductor (χ.primitiveCharacter 2) 1 0 = 1 := by
      unfold jointNumerator
      split <;> norm_num [norm_div]
    simpa [y] using w
  have y := sq 2 1
  rw [one_mul] at y
  have c7 : (7 : ℝ) ≤ χ.conductor := by exact_mod_cast (show 7 ≤ χ.conductor by omega)
  have u : 7 * ‖X‖^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right c7 (sq_nonneg _)).trans x
  by_cases big : 21 ≤ χ.conductor
  · have c21 : (21 : ℝ) ≤ χ.conductor := by exact_mod_cast big
    have b := (mul_le_mul_of_nonneg_right c21 (sq_nonneg _)).trans x
    refine ⟨u,?_,fun _ => ⟨by nlinarith [sq_nonneg ‖X‖],.inl b⟩⟩
    have h := (mul_le_mul_of_nonneg_right c21 (sq_nonneg _)).trans
      (y.trans (pow_le_pow_left₀ (jointNumerator_nonneg ..) (joint_le _ hz) 2))
    linarith
  have high (ne : χ.conductor ≠ 7) : (9 : ℝ) ≤ χ.conductor := by
    exact_mod_cast (show 9 ≤ χ.conductor by omega)
  by_cases odd : Odd χ.conductor
  · obtain ⟨a,b⟩ := even_cubic_at_two χ even cube moves odd (not_le.mp big)
    have v := y.trans (exact_joint odd a b)
    exact ⟨u,(mul_le_mul_of_nonneg_right c7 (sq_nonneg _)).trans v,
      fun ne => ⟨(mul_le_mul_of_nonneg_right (high ne) (sq_nonneg _)).trans x,
        .inr ((mul_le_mul_of_nonneg_right (high ne) (sq_nonneg _)).trans v)⟩⟩
  have c12 : (12 : ℝ) ≤ χ.conductor := by
    rw [Nat.odd_iff] at odd
    exact_mod_cast (show 12 ≤ χ.conductor by omega)
  have w := (mul_le_mul_of_nonneg_right c12 (sq_nonneg _)).trans y
  norm_num [jointNumerator,odd] at w
  refine ⟨u,by nlinarith [sq_nonneg ‖2*X+Y‖],fun ne =>
    ⟨(mul_le_mul_of_nonneg_right (high ne) (sq_nonneg _)).trans x,.inr (by linarith)⟩⟩

namespace Frame
variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] [IsGalois ℚ K]
variable (F : Frame K) [Fintype (K ≃ₐ[ℚ] K)]
local notation "Γ" => (K ≃ₐ[ℚ] K)

/-- The arithmetic estimates in a cubic field, with stronger bounds
when the shortest projected vector has spread nine. -/
theorem projected {N : ℕ} [NeZero N] (π : (ZMod N)ˣ →* Γ)
    (onto : Function.Surjective π)
    (act : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ),
      τ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (1 : ZMod N) ^ (u : ZMod N).val →
      ∀ x : K, (π u x : ℂ) = τ x)
    (x y : K)
    (joint : let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (F.character.comp π)
             ∀ l m : ℂ, Real.sqrt χ.conductor * ‖l * F.coefficient x + m * F.coefficient y‖ ≤
               jointNumerator χ.conductor (χ.primitiveCharacter 2) l m)
    {w : Triple} (m : F.order.Minimal w) :
    7*spread (F.vector x) ≤ 1 ∧ 7*‖2 * F.coefficient x + F.coefficient y‖^2 ≤ 3 ∧
    (spread w = 9 → 9*spread (F.vector x) ≤ 1 ∧
      (21*spread (F.vector x) ≤ 1 ∨ 9*‖2 * F.coefficient x + F.coefficient y‖^2 ≤ 3)) := by
  let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (F.character.comp π)
  have char (u : (ZMod N)ˣ) : χ.toUnitHom u = F.character (π u) := by
    ext
    rw [MulChar.coe_toUnitHom,MulChar.ofUnitHom_coe]
    rfl
  have cube (u : (ZMod N)ˣ) : χ.toUnitHom u ^ 3 = 1 := by rw [char,← map_pow,F.cube,map_one]
  have even : χ.Even := by
    have eq : π (-1) = 1 := by
      have s := F.cube (π (-1))
      rw [show 3 = 2+1 by decide,pow_succ,← map_pow,neg_sq,one_pow,map_one,one_mul] at s
      exact s
    change χ ((-1 : (ZMod N)ˣ) : ZMod N) = 1
    rw [← MulChar.coe_toUnitHom,char,eq,map_one,Units.val_one]
  have moves : ∃ u, χ.toUnitHom u ≠ 1 := by
    obtain ⟨u,hu⟩ := onto (F.e 1)
    refine ⟨u,fun h => ?_⟩
    rw [char,hu,← F.character.map_one,← F.e_zero] at h
    exact one_ne_zero (F.e.injective (F.character_injective h))
  obtain ⟨a,b,d⟩ := joint_estimates χ even cube moves (X := F.coefficient x) (Y := F.coefficient y) joint
  rw [F.coefficient_norm] at a d
  refine ⟨a,b,fun eq => d fun seven => ?_⟩
  have fixed (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ)
      (hτ : τ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (1 : ZMod N) ^ (u : ZMod N).val)
      (fix : ∀ x ∈ K, τ x = x) : χ.toUnitHom u = 1 := by
    have e : π u = 1 := by
      ext v
      exact (act u τ hτ v).trans (fix v v.property)
    rw [char,e,map_one]
  obtain ⟨v,mem,p⟩ := F.conductor_seven χ even moves fixed seven
  have lt := m.least v mem (by rw [p]; norm_num)
  linarith

end Frame
end CatLib.CyclicCubic
