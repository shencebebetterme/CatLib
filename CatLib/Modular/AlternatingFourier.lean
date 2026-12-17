/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:52:23 +08:00
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.LinearCombination


/-! # Fourier orthogonality for alternating orbit sums -/

@[expose] public section
noncomputable section
namespace CatLib.AlternatingFourier

open scoped BigOperators

variable {A W : Type*} [AddCommGroup A] [Group W] [Fintype W] [MulAction W A]
  (B : A →+ AddChar A ℂ) (ε : W →* ℂ)

/-- The alternating orbit sum for a finite group of symmetries of a bicharacter. -/
def kernel (x y : A) : ℂ := ∑ w : W, ε w * B (w • x) y

/-- Translating the second weight by a group element multiplies the sum by its sign. -/
theorem kernel_smul_right
    (invariant : ∀ (w : W) (x y : A), B (w • x) (w • y) = B x y)
    (w : W) (x y : A) : kernel B ε x (w • y) = ε w * kernel B ε x y := by
  unfold kernel
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft w).symm _ _ fun g => by
    change ε g * B (g • x) (w • y) = ε w * (ε (w⁻¹ * g) * B ((w⁻¹ * g) • x) y)
    rw [← invariant w ((w⁻¹ * g) • x) y, ← mul_smul, mul_inv_cancel_left,
      ← mul_assoc, ← map_mul, mul_inv_cancel_left]

/-- The row vanishes at every weight fixed by a sign-reversing element. -/
theorem kernel_eq_zero_of_stabilizer
    (invariant : ∀ (w : W) (x y : A), B (w • x) (w • y) = B x y)
    {y : A} {w : W} (fixed : w • y = y) (negative : ε w = -1) (x : A) :
    kernel B ε x y = 0 := by
  have h := kernel_smul_right B ε invariant w x y
  rw [fixed, negative, neg_one_mul] at h
  linear_combination (1 / 2 : ℂ) * h

variable [Fintype A]

/-- Fourier orthogonality yields the signed charge-conjugation orbit sum when
an alternating row is paired with one unalternated row. -/
theorem kernel_pairing (faithful : Function.Injective B)
    (symmetric : ∀ x y : A, B x y = B y x) [DecidableEq A] (x z : A) :
    ∑ y : A, kernel B ε x y * B y z =
      (Fintype.card A : ℂ) * ∑ w : W, if w • x = -z then ε w else 0 := by
  classical
  have orth (a : A) : ∑ y : A, B a y * B y z =
      if a = -z then (Fintype.card A : ℂ) else 0 := by
    simp_rw [fun y => symmetric y z, ← AddChar.add_apply, ← map_add]
    rw [AddChar.sum_eq_ite]
    have h : B (a + z) = 0 ↔ a = -z := by
      rw [← map_zero B, faithful.eq_iff, add_eq_zero_iff_eq_neg]
    simp only [h]
  unfold kernel
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum, orth]
  split_ifs <;> ring

/-- Sum an alternating row over the regular orbits. The equivalence presents the
free orbits and the remaining singular points, each with a sign-reversing stabilizer. -/
theorem orbit_compression {J T : Type*} [Fintype J] [Fintype T]
    (rep : J → A) (chart : (J × W) ⊕ T ≃ A)
    (regular : ∀ j w, chart (.inl (j,w)) = w • rep j)
    (singular : ∀ t, ∃ w : W, w • chart (.inr t) = chart (.inr t) ∧ ε w = -1)
    (invariant : ∀ (w : W) (a b : A), B (w • a) (w • b) = B a b)
    (x z : A) : ∑ y : A, kernel B ε x y * B y z =
      ∑ j : J, kernel B ε x (rep j) * kernel B ε (rep j) z := by
  rw [← Equiv.sum_comp chart (fun y => kernel B ε x y * B y z), Fintype.sum_sum_type]
  have vanish (t : T) : kernel B ε x (chart (.inr t)) * B (chart (.inr t)) z = 0 := by
    obtain ⟨w, hw, hε⟩ := singular t
    rw [kernel_eq_zero_of_stabilizer B ε invariant hw hε, zero_mul]
  simp only [vanish, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, regular]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [kernel_smul_right B ε invariant]
  rw [show kernel B ε (rep j) z = ∑ w : W, ε w * B (w • rep j) z from rfl,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The square of the unnormalized alternating Fourier matrix, indexed by regular
orbit representatives, is the order of the group of weights times signed reversal. -/
theorem kernel_square {J T : Type*} [Fintype J] [Fintype T] [DecidableEq A]
    (rep : J → A) (chart : (J × W) ⊕ T ≃ A)
    (regular : ∀ j w, chart (.inl (j,w)) = w • rep j)
    (singular : ∀ t, ∃ w : W, w • chart (.inr t) = chart (.inr t) ∧ ε w = -1)
    (invariant : ∀ (w : W) (a b : A), B (w • a) (w • b) = B a b)
    (faithful : Function.Injective B) (symmetric : ∀ x y : A, B x y = B y x)
    (i k : J) : ∑ j : J, kernel B ε (rep i) (rep j) * kernel B ε (rep j) (rep k) =
      (Fintype.card A : ℂ) * ∑ w : W, if w • rep i = -rep k then ε w else 0 := by
  rw [← orbit_compression B ε rep chart regular singular invariant]
  exact kernel_pairing B ε faithful symmetric _ _

omit [Fintype A] in
/-- Symmetry of the bilinear pairing gives symmetry of its alternating sum
for a sign character, by replacing each Weyl element with its inverse. -/
theorem kernel_symmetric (invariant : ∀ (w : W) (x y : A), B (w • x) (w • y) = B x y)
    (symmetric : ∀ x y : A, B x y = B y x) (inversion : ∀ w, ε w⁻¹ = ε w)
    (x y : A) : kernel B ε x y = kernel B ε y x := by
  unfold kernel
  apply Fintype.sum_equiv (Equiv.inv W)
  intro w
  change ε w * B (w • x) y = ε w⁻¹ * B (w⁻¹ • y) x
  rw [inversion, ← invariant w (w⁻¹ • y) x, smul_inv_smul, symmetric]

/-- Complex conjugation negates the second weight when the sign is real. -/
theorem kernel_conj (realSign : ∀ w, star (ε w) = ε w) (x y : A) :
    star (kernel B ε x y) = kernel B ε x (-y) := by
  change (starRingEnd ℂ) _ = _
  simp only [kernel, map_sum, map_mul, starRingEnd_apply, realSign]
  apply Finset.sum_congr rfl
  intro w _
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  rfl

/-- Hermitian orthogonality needs only the regular orbits and vanishing at singular
points. Distinct regular rows are orthogonal and each has squared length `|A|`. -/
theorem kernel_orthogonality {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J]
    (rep : J → A) (chart : (J × W) ⊕ T ≃ A)
    (regular : ∀ j w, chart (.inl (j,w)) = w • rep j)
    (singular : ∀ t, ∃ w : W, w • chart (.inr t) = chart (.inr t) ∧ ε w = -1)
    (invariant : ∀ (w : W) (a b : A), B (w • a) (w • b) = B a b)
    (faithful : Function.Injective B) (symmetric : ∀ x y : A, B x y = B y x)
    (inversion : ∀ w, ε w⁻¹ = ε w) (realSign : ∀ w, star (ε w) = ε w) (i k : J) :
    ∑ j : J, kernel B ε (rep i) (rep j) * star (kernel B ε (rep k) (rep j)) =
      if i = k then (Fintype.card A : ℂ) else 0 := by
  classical
  have conjrow (j : J) : star (kernel B ε (rep k) (rep j)) = kernel B ε (rep j) (-rep k) := by
    rw [kernel_symmetric B ε invariant symmetric inversion, kernel_conj B ε realSign]
  simp_rw [conjrow]
  rw [← orbit_compression B ε rep chart regular singular invariant,
    kernel_pairing B ε faithful symmetric]
  have single (w : W) : w • rep i = - -rep k ↔ i = k ∧ w = 1 := by
    rw [neg_neg, ← one_smul W (rep k), ← regular, ← regular,
      chart.injective.eq_iff, Sum.inl.injEq, Prod.mk.injEq]
  simp_rw [single]
  by_cases h : i = k <;> simp [h]


variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq A]
  (rep : J → A) (chart : (J × W) ⊕ T ≃ A)
  (regular : ∀ j w, chart (.inl (j,w)) = w • rep j)
  (singular : ∀ t, ∃ w : W, w • chart (.inr t) = chart (.inr t) ∧ ε w = -1)
  (invariant : ∀ (w : W) (a b : A), B (w • a) (w • b) = B a b)
  (faithful : Function.Injective B) (symmetric : ∀ x y : A, B x y = B y x)
  (dual : Equiv.Perm J) (longest : W)
  (opposition : ∀ k, longest • rep (dual k) = -rep k)
  (scale : ℂ) (phase : scale ^ 2 * (Fintype.card A : ℂ) * ε longest = 1)

/-- The signed Weyl sum with a common normalization at all entries. -/
def normalizedMatrix : Matrix J J ℂ :=
  Matrix.of fun i j => scale * kernel B ε (rep i) (rep j)

include regular singular invariant faithful symmetric opposition phase in
/-- With the Weyl opposition element and the square of the normalization fixed,
the normalized Fourier matrix squares to the charge-conjugation permutation. -/
theorem normalizedMatrix_square :
    normalizedMatrix B ε rep scale ^ 2 = Equiv.Perm.permMatrix ℂ dual⁻¹ := by
  classical
  ext i k
  have single (w : W) : w • rep i = -rep k ↔ i = dual k ∧ w = longest := by
    rw [← opposition k, ← regular, ← regular, chart.injective.eq_iff, Sum.inl.injEq, Prod.mk.injEq]
  rw [sq, Matrix.mul_apply]
  change (∑ j : J, scale * kernel B ε (rep i) (rep j) *
    (scale * kernel B ε (rep j) (rep k))) = _
  have factor (j : J) : scale * kernel B ε (rep i) (rep j) *
      (scale * kernel B ε (rep j) (rep k)) =
      scale ^ 2 * (kernel B ε (rep i) (rep j) * kernel B ε (rep j) (rep k)) := by ring
  simp_rw [factor]
  rw [← Finset.mul_sum, kernel_square B ε rep chart regular singular invariant faithful symmetric]
  change _ = if k ∈ dual.symm.toPEquiv i then (1 : ℂ) else 0
  simp_rw [single]
  by_cases h : i = dual k
  · have he : dual.symm i = k := dual.symm_apply_eq.mpr h
    simpa [h, he, Equiv.toPEquiv_apply, ← mul_assoc] using phase
  · have he : dual.symm i ≠ k := fun e => h (dual.symm_apply_eq.mp e)
    simp [h, he, Equiv.toPEquiv_apply]

include regular singular invariant faithful symmetric opposition phase in
/-- The alternating Fourier matrix on the regular orbits is invertible. -/
theorem normalizedMatrix_isUnit : IsUnit (normalizedMatrix B ε rep scale) := by
  apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
  rw [normalizedMatrix_square B ε rep chart regular singular invariant faithful symmetric
    dual longest opposition scale phase]
  exact ((Group.isUnit dual).map (Matrix.permMatrixHom : Equiv.Perm J →* Matrix J J ℂ))

omit [DecidableEq A] in
include regular singular invariant faithful symmetric in
/-- With a scalar of squared absolute value `1/|A|`, the matrix of alternating
characters is unitary, independently of the opposition element. -/
theorem normalizedMatrix_unitary (inversion : ∀ w, ε w⁻¹ = ε w)
    (realSign : ∀ w, star (ε w) = ε w)
    (normScale : scale * star scale * (Fintype.card A : ℂ) = 1) :
    normalizedMatrix B ε rep scale ∈ Matrix.unitaryGroup J ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ j : J, scale * kernel B ε (rep i) (rep j) *
    star (scale * kernel B ε (rep k) (rep j))) = _
  have factor (j : J) : scale * kernel B ε (rep i) (rep j) *
      star (scale * kernel B ε (rep k) (rep j)) =
      (scale * star scale) * (kernel B ε (rep i) (rep j) * star (kernel B ε (rep k) (rep j))) := by
    rw [star_mul]
    ring
  simp_rw [factor]
  rw [← Finset.mul_sum, kernel_orthogonality B ε rep chart regular singular invariant
    faithful symmetric inversion realSign]
  by_cases h : i = k
  · simpa only [ite_eq_left h] using normScale
  · simp only [ite_eq_right h, mul_zero]

end CatLib.AlternatingFourier
