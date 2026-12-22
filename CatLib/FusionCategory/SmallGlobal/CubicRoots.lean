/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:00:29 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicOrbits

/-! # The three conjugates of the Perron label dimension -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

namespace Frame
variable (H : Frame r)
local notation "x" => d H.b
local notation "τ" => H.σ

theorem q_sq : ∑ i, H.q i ^ 2 = 6 := by
  have h := H.dim
  rw [H.sum] at h
  simp only [H.dim_A,H.phase_sq,H.B_sq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at h
  linear_combination h

theorem q_real (i : Fin 3) : ((H.q i).re : ℂ) = H.q i :=
  Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real _ r.isSpherical (H.aut i) H.b.rep)

theorem q_int (i : Fin 3) : IsIntegral ℤ (H.q i) :=
  (pivotalDimension_isIntegral ℂ r.toBraidingTwist.toPivotal H.b.rep).map
    (H.aut i).toRingHom.toIntAlgHom

theorem q_ne (i : Fin 3) : H.q i ≠ 0 :=
  (map_ne_zero (H.aut i)).mpr (ribbonSimpleDimension_ne_zero r _)

/-- The first trace is a multiple of three. It is also even as the
second trace is six. Cauchy bounds its absolute value by √18. -/
theorem q_sum : ∑ i, H.q i = 0 := by
  obtain ⟨m,hm⟩ := H.trace 1
  simp only [pow_one] at hm
  have tr : ∑ i, H.q i = 3 * (m:ℂ) := by rw [Fin.sum_univ_three]; exact hm
  let y (i : Fin 3) := H.q i - (m:ℂ)
  have z : ∑ i, y i = 0 := by simp [y,Finset.sum_sub_distrib,tr]
  have sq : ∑ i, y i ^ 2 = ((6 - 3*m^2:ℤ):ℂ) := by
    simp only [y,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,tr,H.q_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have even := even_square_sum_of_zero y (fun i => (H.q_int i).sub (isIntegral_intCast _)) z sq
  have le : 0 ≤ 6 - 3*m^2 := by
    have e : (∑ i, ((H.q i).re - m)^2) = ((6 - 3*m^2:ℤ):ℝ) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_sub,
        Complex.ofReal_intCast,H.q_real] using! sq
    exact_mod_cast (Finset.sum_nonneg (fun i _ => sq_nonneg _) |>.trans_eq e)
  have h : m = 0 := by
    have lo : -1 ≤ m := by by_contra! neg; nlinarith
    have hi : m ≤ 1 := by by_contra! neg; nlinarith
    rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with e | e | e
    · rw [e] at even
      norm_num at even
    · exact e
    · rw [e] at even
      norm_num at even
  simp [tr,h]


private theorem strict_product {a b c : ℝ} (sm : a+b+c = 0)
    (sq : a^2+b^2+c^2 = 6) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    (a*b*c)^2 < 4 := by
  have pos := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab)
    (sub_ne_zero.mpr bc)) (sub_ne_zero.mpr ca))
  have e : ((a-b)*(b-c)*(c-a))^2 + 27 * (a*b*c)^2 = 108 := by
    rw [show c = -(a+b) by linarith] at sq ⊢
    set t := a^2+b^2+(-(a+b))^2
    calc
      _ = t^3 / 2 := by unfold t; ring
      _ = 108 := by rw [show t = 6 from sq]; norm_num
  linarith

theorem q_prod :
    H.q 0 * H.q 1 * H.q 2 = 1 ∨ H.q 0 * H.q 1 * H.q 2 = -1 := by
  obtain ⟨m,hm⟩ := H.trace 3
  have sm := H.q_sum
  have sq := H.q_sq
  rw [Fin.sum_univ_three] at sm sq
  change H.q 0 ^ 3 + H.q 1 ^ 3 + H.q 2 ^ 3 = _ at hm
  have e : H.q 0 * H.q 1 * H.q 2 = (m:ℂ) := by
    generalize H.q 0 = a, H.q 1 = b, H.q 2 = c at hm sm ⊢
    rw [show c = -(a+b) by linear_combination sm] at hm ⊢
    linear_combination hm/3
  have nz : m ≠ 0 := by
    intro z
    exact mul_ne_zero (mul_ne_zero (H.q_ne 0) (H.q_ne 1)) (H.q_ne 2) (by simp [e,z])
  have ne (i j : Fin 3) (n : i ≠ j) : (H.q i).re ≠ (H.q j).re := by
    intro eq
    apply n
    apply H.distinct
    exact congrArg (· ^ 2) ((H.q_real i).symm.trans
      ((congrArg Complex.ofReal eq).trans (H.q_real j)))
  have lt := strict_product (a := (H.q 0).re) (b := (H.q 1).re) (c := (H.q 2).re)
    (by apply Complex.ofReal_injective; push_cast; simpa only [H.q_real] using sm)
    (by apply Complex.ofReal_injective; push_cast; simpa only [H.q_real] using sq)
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  have em : (H.q 0).re * (H.q 1).re * (H.q 2).re = (m:ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul,H.q_real,e,Complex.ofReal_intCast]
  rw [em] at lt
  have small : m^2 < 4 := by exact_mod_cast lt
  have one : m = 1 ∨ m = -1 := by
    have lo : -1 ≤ m := by by_contra! neg; nlinarith
    have hi : m ≤ 1 := by by_contra! neg; nlinarith
    omega
  rw [e]
  rcases one with h|h <;> simp [h]

end Frame
end CatLib.SmallGlobal.Cubic
