/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:06:54 +08:00
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Finite recognition of nonnegative integral Gram factorizations -/

@[expose] public section
namespace CatLib
open Matrix
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Nonzero rows in a natural-number Gram decomposition cost at least one
unit of trace. Each entry is bounded by the square root of its diagonal. -/
theorem exists_bounded_natGramFactor (M : Matrix I J ℕ) :
    let G := M.transpose * M
    ∃ m : Fin (G.trace+1), ∃ A : Fin m.val → (j : J) → Fin ((G j j).sqrt+1),
      ∀ i j, G i j = ∑ b, (A b i).val * (A b j).val := by
  classical
  intro G
  let weight (a : I) := ∑ j, M a j * M a j
  let T := Finset.univ.filter (fun a => 0 < weight a)
  have total : ∑ a, weight a = G.trace := by
    simp only [G,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,weight]
    rw [Finset.sum_comm]
  have size : T.card ≤ G.trace := by
    calc
      T.card = ∑ a ∈ T, 1 := by simp
      _ ≤ ∑ a ∈ T, weight a := Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2
      _ ≤ ∑ a, weight a := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = G.trace := total
  let m : Fin (G.trace+1) := ⟨T.card,Nat.lt_succ_of_le size⟩
  let e : ↥T ≃ Fin m.val := (Fintype.equivFin T).trans (finCongr (Fintype.card_coe T))
  have bound (a : I) (j : J) : M a j ≤ (G j j).sqrt :=
    Nat.le_sqrt.mpr (Finset.single_le_sum (f:=fun x => M x j*M x j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  let A (b : Fin m.val) (j : J) : Fin ((G j j).sqrt+1) :=
    ⟨M (e.symm b).val j, Nat.lt_succ_of_le (bound _ _)⟩
  refine ⟨m,A,fun i j => ?_⟩
  have restrict : ∑ a ∈ T, M a i * M a j = ∑ a, M a i * M a j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ out
    have h : weight a = 0 := by simpa [T] using out
    have le : M a i * M a i ≤ weight a :=
      Finset.single_le_sum (f:=fun k => M a k * M a k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have z : M a i = 0 := (mul_eq_zero.mp (Nat.le_zero.mp (h ▸ le))).elim id id
    simp [z]
  calc
    G i j = ∑ a ∈ T, M a i * M a j := restrict.symm
    _ = ∑ a : ↥T, M a.val i * M a.val j := (Finset.sum_coe_sort T _).symm
    _ = ∑ b, (A b i).val * (A b j).val := (e.symm.sum_comp _).symm

/-- Exhaustive finite Gram test. The trace bounds the number of rows and each
diagonal bounds the entries of the corresponding column. -/
def natGramFactorTest {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) : Bool :=
  let P (m : Fin (G.trace+1)) (A : Fin m.val → (j : Fin n) → Fin ((G j j).sqrt+1)) :=
    ∀ i j, G i j = ∑ b, (A b i).val * (A b j).val
  let test (m) (A) : Decidable (P m A) :=
    @Fintype.decidableForallFintype _ _ (fun i => @Fintype.decidableForallFintype _ _
      (fun j => Nat.decEq (G i j) (∑ b, (A b i).val * (A b j).val)) _) _
  let rows (m) : Decidable (∃ A, P m A) := @Fintype.decidableExistsFintype _ _ (test m) _
  @decide (∃ m A, P m A) (@Fintype.decidableExistsFintype _ _ rows _)

theorem natGramFactorTest_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℕ) :
    natGramFactorTest G = true ↔ ∃ m : ℕ, ∃ M : Matrix (Fin m) (Fin n) ℕ, G = M.transpose * M := by
  simp only [natGramFactorTest,decide_eq_true_eq]
  constructor
  · rintro ⟨m,A,h⟩
    exact ⟨m.val,fun b j => (A b j).val,Matrix.ext h⟩
  · rintro ⟨m,M,rfl⟩
    exact exists_bounded_natGramFactor M

end CatLib
