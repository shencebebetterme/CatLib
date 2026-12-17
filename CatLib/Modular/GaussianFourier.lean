/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:00:50 +08:00
-/
module

public import CatLib.Modular.AlternatingFourier

/-! # The Gaussian transform on alternating orbit sums

For a quadratic refinement `q` of the bicharacter, completing the square
computes the Fourier transform of `q⁻¹`. Summing over free orbits gives
the modular relation `S T⁻¹ S = γ • (T S T)` in the positive convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.AlternatingFourier
variable {A W : Type*} [AddCommGroup A] [Fintype A] [Group W] [Fintype W] [MulAction W A]
  (B : A →+ AddChar A ℂ) (ε : W →* ℂ)
  (symmetric : ∀ x y : A, B x y = B y x)
  (q : A → ℂ) (nz : ∀ x, q x ≠ 0) (even : ∀ x, q (-x) = q x)
  (polar : ∀ x y, q (x + y) = q x * q y * B x y)

include symmetric nz even polar in
/-- Completing the square in the finite Fourier transform of `q⁻¹`. -/
theorem gaussian_pairing (x z : A) :
    ∑ y : A, B x y * (q y)⁻¹ * B y z =
      (∑ y : A, (q y)⁻¹) * (q x * q z * B x z) := by
  rw [← polar, ← Equiv.sum_comp (Equiv.addLeft (-(x + z))) (fun y => (q y)⁻¹),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  change _ = (q (-(x + z) + y))⁻¹ * q (x + z)
  rw [polar (-(x + z)) y, even, map_neg, AddChar.neg_apply', mul_inv_rev, inv_inv,
    mul_inv_rev, map_add, AddChar.add_apply, symmetric y z]
  have h := nz (x + z)
  field_simp

variable (isom : ∀ (w : W) x, q (w • x) = q x)
include symmetric nz even polar isom in
/-- Weyl alternation commutes with the Gaussian transform. -/
theorem gaussian_kernel (x z : A) :
    ∑ y : A, kernel B ε x y * (q y)⁻¹ * B y z =
      (∑ y : A, (q y)⁻¹) * (q x * q z * kernel B ε x z) := by
  unfold kernel
  conv_lhs =>
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
  have h (w : W) : ∑ y : A, B (w • x) y * ((q y)⁻¹ * B y z) =
      (∑ y : A, (q y)⁻¹) * (q x * q z * B (w • x) z) := by
    simp_rw [← mul_assoc]
    rw [gaussian_pairing B symmetric q nz even polar, isom]
    ring
  simp_rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {J T : Type*} [Fintype J] [Fintype T]
    (rep : J → A) (chart : (J × W) ⊕ T ≃ A)
    (regular : ∀ j w, chart (.inl (j,w)) = w • rep j)
    (singular : ∀ t, ∃ w : W, w • chart (.inr t) = chart (.inr t) ∧ ε w = -1)
    (invariant : ∀ (w : W) (a b : A), B (w • a) (w • b) = B a b)

include regular singular invariant symmetric nz even polar isom in
/-- Compress the Gaussian identity to the open orbits. -/
theorem gaussian_orbits (x z : A) :
    ∑ j : J, kernel B ε x (rep j) * (q (rep j))⁻¹ * kernel B ε (rep j) z =
      (∑ y : A, (q y)⁻¹) * (q x * q z * kernel B ε x z) := by
  rw [← gaussian_kernel B ε symmetric q nz even polar isom,
    ← Equiv.sum_comp chart (fun y => kernel B ε x y * (q y)⁻¹ * B y z),
    Fintype.sum_sum_type]
  have vanish (t : T) : kernel B ε x (chart (.inr t)) = 0 := by
    obtain ⟨w, hw, hε⟩ := singular t
    exact kernel_eq_zero_of_stabilizer B ε invariant hw hε x
  simp only [vanish, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type,
    regular, isom]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [kernel_smul_right B ε invariant]
  rw [show kernel B ε (rep j) z = ∑ w : W, ε w * B (w • rep j) z from rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

end CatLib.AlternatingFourier
