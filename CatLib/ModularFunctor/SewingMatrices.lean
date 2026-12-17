/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:34:25 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Nonnegative integral sewing matrices with full support -/

@[expose] public section
namespace CatLib.ModularFunctor
open Matrix
open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A positive entry in every column ensures that multiplying by a natural
matrix detects every increase of a vector above the constant vector one. -/
private theorem mulVec_detects_one (M : Matrix I I ℕ) (support : ∀ j, ∃ i, 0 < M i j)
    (v : I → ℕ) (hv : ∀ j, 1 ≤ v j) (h : M *ᵥ v = M *ᵥ 1) : v = 1 := by
  funext j
  obtain ⟨i, hij⟩ := support j
  have heq : ∑ k, M i k = ∑ k, M i k * v k := by
    simpa [Matrix.mulVec, dotProduct] using congrFun h.symm i
  have hle (k : I) (_ : k ∈ Finset.univ) : M i k ≤ M i k * v k := by
    simpa using Nat.mul_le_mul_left (M i k) (hv k)
  have hj := (Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ _)
  change v j = 1
  nlinarith

/-- In the finite label case, symmetric integral two-point and sewing multiplicities
with no zero rows satisfying `A B A = A` are the same involutory permutation matrix. -/
theorem sewingMatrices_eq_involution (A B : Matrix I I ℕ) (symA : A.IsSymm) (symB : B.IsSymm)
    (fullA : ∀ i, ∃ j, 0 < A i j) (fullB : ∀ i, ∃ j, 0 < B i j)
    (sew : A * B * A = A) :
    ∃ d : I → I, Function.Involutive d ∧ B = A ∧ ∀ i j, A i j = if d i = j then 1 else 0 := by
  classical
  have positive (M : Matrix I I ℕ) (full : ∀ i, ∃ j, 0 < M i j)
      (v : I → ℕ) (hv : ∀ j, 1 ≤ v j) (i : I) : 1 ≤ (M *ᵥ v) i := by
    obtain ⟨j, hj⟩ := full i
    apply le_trans (b := M i j * v j)
    · exact Nat.mul_pos hj (hv j)
    · exact Finset.single_le_sum (f := fun k => M i k * v k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
  have av := positive A fullA 1 (fun _ => le_refl _)
  have bv := positive B fullB 1 (fun _ => le_refl _)
  have eqn : A *ᵥ (B *ᵥ (A *ᵥ 1)) = A *ᵥ 1 := by rw [mulVec_mulVec, mulVec_mulVec, sew]
  have ba := mulVec_detects_one A (fun j => by obtain ⟨i, hi⟩ := fullA j; exact ⟨i, (symA.apply j i).symm ▸ hi⟩)
    (B *ᵥ (A *ᵥ 1)) (positive B fullB _ av) eqn
  have b1 : B *ᵥ 1 = 1 := by
    funext i
    apply le_antisymm _ (bv i)
    calc
      _ ≤ (B *ᵥ (A *ᵥ 1)) i := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (av j)
      _ = 1 := congrFun ba i
  have a1 := mulVec_detects_one B (fun j => by obtain ⟨i, hi⟩ := fullB j; exact ⟨i, (symB.apply j i).symm ▸ hi⟩)
    (A *ᵥ 1) av (ba.trans b1.symm)
  choose d hd using fullA
  have rows (i j : I) : A i j = if d i = j then 1 else 0 := by
    have hsum : ∑ k, A i k = 1 := by simpa [Matrix.mulVec, dotProduct] using congrFun a1 i
    have total := Finset.sum_erase_add Finset.univ (fun k => A i k) (Finset.mem_univ (d i))
    rw [hsum] at total
    have hp := hd i
    split_ifs with h
    · subst j; omega
    · have hj := Finset.single_le_sum (f := fun k => A i k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ j⟩)
      omega
  have inv : Function.Involutive d := by
    intro i
    have h := symA.apply i (d i)
    rw [rows, rows] at h
    split_ifs at h <;> simp_all
  have aa : A * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (d i)]
    · simp [rows, inv i, Matrix.one_apply]
    · intro k _ hk
      simp [rows i k, Ne.symm hk]
    · simp
  refine ⟨d, inv, ?_, rows⟩
  calc
    B = (A * A) * B * (A * A) := by simp [aa]
    _ = A * (A * B * A) * A := by simp [mul_assoc]
    _ = A := by rw [sew, aa, one_mul]

/-- Full support of the two-point matrix alone does not imply the matrix
claim used in BK's proof of 5.3.9. The second kernel label can be absent. -/
theorem twoPointSupport_counterexample :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℕ, A.IsSymm ∧ B.IsSymm ∧
      (∀ i, ∃ j, 0 < A i j) ∧ A * B * A = A ∧ B ≠ A := by
  refine ⟨!![1, 1; 1, 1], !![1, 0; 0, 0], by decide, by decide, ?_, by decide, by decide⟩
  intro i
  exact ⟨0, by fin_cases i <;> decide⟩

end CatLib.ModularFunctor
