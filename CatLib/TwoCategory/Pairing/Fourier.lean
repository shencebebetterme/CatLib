/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:56:18 +08:00
-/
module

public import CatLib.TwoCategory.Pairing.Reduction
public import CatLib.TwoCategory.Pairing.Trace
public import Mathlib.Data.Matrix.Mul

/-! # Orthogonality and inversion of the surface–particle pairing

Both indices are kept distinct. In particular the backward matrix sums
over surfaces, while the forward matrix sums over particles. Reduction
by both radicals produces a pair of mutually inverse transforms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing

variable {A P : Type*} [AddCommGroup A] [AddCommGroup P] (χ : Table A P)

/-- The matrix with entries given by the closed 2-cells. -/
def matrix : Matrix A P ℂ := Matrix.of (framedS χ)

/-- The backward transform uses the inverse particle, without normalization. -/
def backward : Matrix P A ℂ := Matrix.of fun p a => framedS χ a (-p)

@[simp] theorem matrix_apply (a : A) (p : P) : matrix χ a p = χ a p := framedS_eq _ _ _

@[simp] theorem backward_apply (p : P) (a : A) : backward χ p a = χ a (-p) :=
  framedS_eq _ _ _

/-- The Gram entry of two rows counts all particles if the rows coincide
and vanishes otherwise. This formula also applies to singular pairings. -/
theorem row_orthogonality [Fintype P] (a b : A) [Decidable (a - b ∈ χ.ker)] :
    (matrix χ * backward χ) a b = if a - b ∈ χ.ker then (Fintype.card P : ℂ) else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [matrix_apply, backward_apply, ← AddChar.sub_apply, ← map_sub]
  exact @AddChar.sum_eq_ite _ _ _ _ _ _ (χ (a - b)) ‹Decidable (a - b ∈ χ.ker)›

/-- The column Gram entry detects the transparent particles. -/
theorem column_orthogonality [Fintype A] (p q : P)
    [Decidable (q - p ∈ (transpose χ).ker)] :
    (backward χ * matrix χ) p q =
      if q - p ∈ (transpose χ).ker then (Fintype.card A : ℂ) else 0 := by
  convert row_orthogonality (transpose χ) q p using 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [matrix_apply, backward_apply, transpose_apply, AddChar.map_neg_eq_inv]
  exact mul_comm _ _

theorem matrix_backward [Fintype P] [DecidableEq A] (h : Function.Injective χ) :
    matrix χ * backward χ = (Fintype.card P : ℂ) • (1 : Matrix A A ℂ) := by
  classical
  ext a b
  rw [row_orthogonality]
  simp [χ.ker_eq_bot h, sub_eq_zero, Matrix.one_apply]

theorem backward_matrix [Fintype A] [DecidableEq P] (h : Function.Injective (transpose χ)) :
    backward χ * matrix χ = (Fintype.card A : ℂ) • (1 : Matrix P P ℂ) := by
  classical
  ext p q
  rw [column_orthogonality]
  simp [(transpose χ).ker_eq_bot h, sub_eq_zero, Matrix.one_apply, eq_comm]

/-- Two-sided Fourier inversion after dividing by the number of particles. -/
theorem inversion [Fintype P] [Fintype A] [DecidableEq A] [DecidableEq P]
    (h : Nondegenerate χ) :
    let T := (Fintype.card P : ℂ)⁻¹ • backward χ
    matrix χ * T = 1 ∧ T * matrix χ = 1 := by
  have hn : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul, matrix_backward χ h.1,
    backward_matrix χ h.2, card_eq χ h]
  simp [smul_smul, hn]

/-- The original framed pairing factors through a nondegenerate pairing
of visible surfaces and particles, computed again as a closed 2-cell. -/
theorem framedS_factor (a : A) (p : P) :
    framedS χ a p = framedS (reduced χ) (QuotientAddGroup.mk a) (QuotientAddGroup.mk p) := by
  simp

/-- In a finite nondegenerate pairing, every subgroup is the full
centralizer of its centralizer. A character of the quotient separates
each excluded label, and perfectness realizes that character by a particle. -/
theorem doubleCentralizer [Finite A] [Finite P] (h : Nondegenerate χ) (K : AddSubgroup A) :
    centralizer χ (centralizer (transpose χ) K) = K := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite P
  refine le_antisymm ?_ (le_doubleCentralizer χ K)
  intro a ha
  apply (QuotientAddGroup.eq_zero_iff a).mp
  apply AddChar.forall_apply_eq_zero.mp
  intro ψ
  obtain ⟨p, hp⟩ := (characterEquiv (transpose χ) ⟨h.2,h.1⟩).surjective
    (ψ.compAddMonoidHom (QuotientAddGroup.mk' K))
  change transpose χ p = _ at hp
  have hK : p ∈ centralizer (transpose χ) K := by
    intro b hb
    rw [hp]
    change ψ (QuotientAddGroup.mk b) = 1
    rw [(QuotientAddGroup.eq_zero_iff b).mpr hb, AddChar.map_zero_eq_one]
  have hpa : transpose χ p a = 1 := ha p hK
  rw [hp] at hpa
  exact hpa

end CatLib.TwoCategory.Pairing
