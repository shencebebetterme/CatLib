/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:18:24 +08:00
-/
module

public import CatLib.LinearAlgebra.NatGramFactor

/-! # Integral Gram factorizations containing prescribed rows -/

@[expose] public section

namespace CatLib

/-- Any choice of rows of a natural matrix leaves a nonnegative integral Gram
decomposition of the residual matrix, entry by entry. -/
theorem FusionTable.gram_eq_sum_rows_add_compl {I J : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I J ℕ) (s : Finset I) (i j : J) :
    (M.transpose * M) i j = (∑ b ∈ s, M b i * M b j) + ∑ b ∈ sᶜ, M b i * M b j :=
  (Finset.sum_add_sum_compl s (fun b => M b i * M b j)).symm

/-- Test whether all the rows of `P` occur in a nonnegative integral Gram
factor of `G`, with their prescribed multiplicities. Entrywise comparison
ensures that subtraction computes the actual residual. -/
def natGramFactorTestWithRows {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℕ)
    (P : Matrix (Fin k) (Fin n) ℕ) : Bool :=
  let dom : Decidable (∀ i j, (P.transpose * P) i j ≤ G i j) :=
    @Fintype.decidableForallFintype _ _ (fun i => @Fintype.decidableForallFintype _ _
      (fun j => Nat.decLe ((P.transpose * P) i j) (G i j)) _) _
  @decide _ dom &&
    natGramFactorTest (G - P.transpose * P)

/-- An embedding of the row indices counts repeated prescribed rows separately. -/
theorem natGramFactorTestWithRows_iff {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℕ)
    (P : Matrix (Fin k) (Fin n) ℕ) :
    natGramFactorTestWithRows G P = true ↔
      ∃ m : ℕ, ∃ M : Matrix (Fin m) (Fin n) ℕ, ∃ e : Fin k ↪ Fin m,
        G = M.transpose * M ∧ ∀ b, M (e b) = P b := by
  classical
  simp only [natGramFactorTestWithRows, Bool.and_eq_true, decide_eq_true_eq, natGramFactorTest_iff]
  constructor
  · rintro ⟨dom, m, A, residual⟩
    let M : Matrix (Fin (k + m)) (Fin n) ℕ := Fin.append P A
    refine ⟨k+m, M, Fin.castAddEmb m, Matrix.ext fun i j => ?_, Fin.append_left P A⟩
    have entry := congrFun (congrFun residual i) j
    change G i j - (P.transpose * P) i j = (A.transpose * A) i j at entry
    calc
      G i j = (P.transpose * P) i j + (A.transpose * A) i j := by
        have := dom i j
        omega
      _ = (M.transpose * M) i j := by
        change (∑ b, P b i * P b j) + ∑ b, A b i * A b j = ∑ b, M b i * M b j
        have left (b : Fin k) (x : Fin n) : M (Fin.castAdd m b) x = P b x :=
          congrFun (Fin.append_left P A b) x
        have right (b : Fin m) (x : Fin n) : M (Fin.natAdd k b) x = A b x :=
          congrFun (Fin.append_right P A b) x
        rw [Fin.sum_univ_add]
        simp only [left, right]
  · rintro ⟨m, M, e, rfl, rows⟩
    let s := Finset.univ.map e
    let A : Matrix (Fin m) (Fin n) ℕ := fun b j => if b ∈ s then 0 else M b j
    have split (i j : Fin n) : (M.transpose * M) i j =
        (P.transpose * P) i j + (A.transpose * A) i j := by
      have selected : (∑ b ∈ s, M b i * M b j) = (P.transpose * P) i j := by
        simp [s, rows, Matrix.mul_apply]
      have zero : (∑ b ∈ s, A b i * A b j) = 0 :=
        Finset.sum_eq_zero fun b hb => by simp [A, hb]
      have rest : (∑ b ∈ sᶜ, A b i * A b j) = ∑ b ∈ sᶜ, M b i * M b j :=
        Finset.sum_congr rfl fun b hb => by simp [A, Finset.mem_compl.mp hb]
      rw [FusionTable.gram_eq_sum_rows_add_compl M s, selected,
        FusionTable.gram_eq_sum_rows_add_compl A s, zero, zero_add, rest]
    refine ⟨fun i j => by rw [split]; omega, m, A, Matrix.ext fun i j => ?_⟩
    change (M.transpose * M) i j - (P.transpose * P) i j = _
    rw [split, Nat.add_sub_cancel_left]

/-- Extract prescribed rows directly from a Gram factor indexed by any finite type. -/
theorem natGramFactorTestWithRows_of_gram {I : Type*} [Fintype I] {n k : ℕ}
    (M : Matrix I (Fin n) ℕ) (e : Fin k ↪ I) :
    natGramFactorTestWithRows (M.transpose * M) (fun b => M (e b)) = true := by
  classical
  let q := Fintype.equivFin I
  apply (natGramFactorTestWithRows_iff _ _).mpr
  refine ⟨_, fun a => M (q.symm a), e.trans q.toEmbedding, Matrix.ext fun i j => ?_, ?_⟩
  · exact (q.symm.sum_comp (fun b => M b i * M b j)).symm
  · intro b
    exact congrArg M (q.symm_apply_apply (e b))

end CatLib
