/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:13:29 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.RefinementSpace

/-! # Homogeneous refinements and the radical of a power of a pairing -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
open IsSymmetricBicharacter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A : Type*} [AddCommGroup A] {χ : A → A → ℂˣ} {q : A → ℂˣ}

def Homogeneous (q : A → ℂˣ) : Prop := ∀ (n : ℤ) a, q (n • a) = q a ^ (n^2)

variable [IsSymmetricBicharacter χ]

omit [IsSymmetricBicharacter χ] in
theorem Refines.diagonal (e : Refines χ q) (h : Homogeneous q) (x : A) :
    χ x x = q x ^ 2 := by
  have w := h 2 x
  rw [two_zsmul,e x x,show (2:ℤ)^2 = 4 by decide] at w
  apply mul_right_cancel (b:=q x*q x)
  rw [w]
  group

theorem Refines.homogeneous (e : Refines χ q) (h : ∀ x, χ x x = q x ^ 2) :
    Homogeneous q := by
  have pos (n : ℕ) (x : A) : q (n • x) = q x ^ (n^2) := by
    induction n with
    | zero => simp [e.zero]
    | succ n ih =>
      rw [succ_nsmul,e _ _,ih,nsmul_left χ,h,← pow_mul,← pow_succ,← pow_add]
      congr 1
      ring
  have neg (x : A) : q (-x) = q x := by
    have w := e x (-x)
    rw [add_neg_cancel,e.zero,map_neg_right (χ:=χ),h,sq,← mul_assoc,
      mul_inv_rev, mul_assoc _ _ (q x),inv_mul_cancel,mul_one] at w
    exact (inv_mul_eq_one.mp w.symm).symm
  intro n x
  have lift (j : ℕ) : q ( (j : ℤ) • x) = q x ^ ((j : ℤ)^2) := by
    rw [natCast_zsmul,← Nat.cast_pow,zpow_natCast,pos]
  cases n with
  | ofNat n => exact lift n
  | negSucc n =>
    rw [Int.negSucc_eq,neg_smul,neg,neg_sq]
    simpa using lift (n+1)

variable [Fintype A]

omit [IsSymmetricBicharacter χ] in
theorem constant_of_nonzero_sum (f : A → ℂˣ) (hf : ∀ a b, f (a+b) = f a * f b)
    (nz : ∑ b, (f b : ℂ) ≠ 0) (a : A) : f a = 1 := by
  apply Units.ext
  apply mul_right_cancel₀ nz
  rw [Units.val_one,one_mul,Finset.mul_sum]
  simp_rw [← Units.val_mul,← hf]
  exact Equiv.sum_comp (Equiv.addLeft a) (fun b => (f b : ℂ))

section Perfect
variable (χ) [IsNondegenerateBicharacter χ]
omit [IsSymmetricBicharacter χ]

/-- Average the square defects of all translates. Their Fourier sum is
supported on the two-torsion, where the defect is always trivial. -/
theorem homogeneous_refinement : ∃ q : Refinements χ, Homogeneous q.val := by
  obtain ⟨q,e⟩ := exists_refinement χ
  let r : Refinements χ := ⟨q,e⟩
  let f (x a : A) := (shift χ r x).val a ^ 2 / χ a a
  have aux (a x : A) : f x a = χ x (2 • a) * (q a ^ 2 / χ a a) := by
    change (χ x a * q a)^2 / _ = _
    rw [mul_pow,nsmul_right χ,mul_div_assoc]
  have s (a : A) : (∑ x, (f x a : ℂ)) =
      if 2 • a = 0 then (Fintype.card A : ℂ) else 0 := by
    simp only [aux,Units.val_mul,← Finset.sum_mul,sum_bicharacter_left_eq_ite (χ:=χ)]
    split
    · rename_i d
      have w := e a a
      rw [← two_nsmul,d,e.zero,← sq] at w
      have t : χ a a ^ 2 = 1 := by rw [← nsmul_left,d,map_zero_left (χ:=χ)]
      have u : q a ^ 2 = χ a a :=
        mul_left_cancel (a:=χ a a) (w.symm.trans (by rw [← sq,t]))
      rw [u,div_self',Units.val_one,mul_one]
    · rw [zero_mul]
  have nz : ∑ x, ∑ a, (f x a : ℂ) ≠ 0 := by
    rw [Finset.sum_comm]
    simp_rw [s]
    have h : (∑ a : A, if 2 • a = 0 then (Fintype.card A : ℂ) else 0) =
        (Fintype.card A : ℂ) * torsion A 2 := by
      rw [← torsion_sum,Finset.mul_sum]
      simp [mul_ite]
    rw [h]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr (torsion_pos _).ne')
  obtain ⟨x,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  refine ⟨shift χ r x,(shift χ r x).property.homogeneous fun a => ?_⟩
  have mul (a b : A) : f x (a+b) = f x a * f x b := by
    unfold f
    rw [(shift χ r x).property,map_add_left (χ:=χ),map_add_right (χ:=χ),
        map_add_right (χ:=χ),IsSymmetricBicharacter.symm (χ:=χ) b a]
    apply Additive.ofMul.injective
    simp only [sq, ofMul_div, ofMul_mul]
    abel
  exact (div_eq_one.mp (constant_of_nonzero_sum (f x) mul ne a)).symm

theorem Refines.zero_iff {q : A → ℂˣ} (e : Refines χ q) (n : ℕ) :
    gauss q n = 0 ↔ ∃ a, n • a = 0 ∧ q a ^ n ≠ 1 := by
  constructor
  · intro zero
    by_contra! all
    have w := norm_sum χ e.norm n (n • ·)
      (fun a b => by rw [e a b,mul_pow,mul_pow,nsmul_left χ]) all
    rw [zero,norm_zero,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),torsion_sum] at w
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr (torsion_pos _).ne')) w.symm
  · rintro ⟨a,d,ne⟩
    have w := Equiv.sum_comp (Equiv.addLeft a) fun b => (q b : ℂ)^n
    have t (b : A) : (q (a+b) : ℂ)^n = (q a : ℂ)^n * (q b : ℂ)^n := by
      rw [← Units.val_pow_eq_pow_val,e a b,mul_pow,← nsmul_left,d,
        map_zero_left (χ:=χ),one_mul,mul_pow,Units.val_mul,
        Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    simp only [Equiv.coe_addLeft,t,← Finset.mul_sum] at w
    by_contra nz
    exact ne (Units.ext (by rw [Units.val_pow_eq_pow_val]
                            exact mul_right_cancel₀ nz (w.trans (one_mul _).symm)))

end Perfect
end CatLib.Bicharacter
