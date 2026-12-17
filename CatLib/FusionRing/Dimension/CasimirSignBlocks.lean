/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:23:24 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.NoncommRing

/-! # The two Casimir blocks of a sign cover

In the ordinary basis the positive and negative channel matrices are
interchanged by the sign. A unimodular change of basis makes the Casimir
block triangular, even over the integers.
-/

@[expose] public section
namespace CatLib.CasimirSignBlocks
open Matrix
open scoped Matrix
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The characteristic polynomial of an operator commuting with the
exchange of the two summands splits into the two sign polynomials. -/
theorem exchange_charpoly (X Y : Matrix ι ι R) :
    (fromBlocks X Y Y X).charpoly = (X+Y).charpoly*(X-Y).charpoly := by
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks 1 0 (-1) 1
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) R := fromBlocks 1 0 1 1
  let A := fromBlocks X Y Y X
  have cancel : J*L = 1 := by simp [L,J,fromBlocks_multiply]
  have changeBasis : L*A*J = fromBlocks (X+Y) Y 0 (X-Y) := by
    simp only [L,A,J,fromBlocks_multiply,one_mul,zero_mul,zero_add,neg_mul,mul_one,mul_zero,
      add_zero]
    congr 1 <;> abel
  calc
    A.charpoly = ((A*J)*L).charpoly := by rw [mul_assoc,cancel,mul_one]
    _ = (L*A*J).charpoly := by rw [Matrix.charpoly_mul_comm,← mul_assoc]
    _ = _ := by rw [changeBasis,Matrix.charpoly_fromBlocks_zero₂₁]

variable {κ : Type*} [Fintype κ]

/-- The Casimir in a self-dual orthonormal basis is the sum of the
left multiplication matrices times their transposes. -/
def casimir (M : κ → Matrix ι ι R) : Matrix ι ι R := ∑ k, M k*(M k)ᵀ

/-- One positive and one negative cover basis vector lie above each
original basis vector. Their two Casimir summands have the same blocks. -/
theorem cover_charpolys (P N : κ → Matrix ι ι R) :
    (casimir (fun k => fromBlocks (P k) (N k) (N k) (P k))).charpoly =
      (casimir (fun k => P k+N k)).charpoly * (casimir (fun k => P k-N k)).charpoly ∧
    (casimir (fun k => fromBlocks (P k) (N k) (N k) (P k)) +
     casimir (fun k => fromBlocks (N k) (P k) (P k) (N k))).charpoly =
      (2 • casimir (fun k => P k+N k)).charpoly *
      (2 • casimir (fun k => P k-N k)).charpoly := by
  let X (k : κ) := P k*(P k)ᵀ + N k*(N k)ᵀ
  let Y (k : κ) := P k*(N k)ᵀ + N k*(P k)ᵀ
  have sumBlocks (a b : κ → Matrix ι ι R) :
      (∑ k, fromBlocks (a k) (b k) (b k) (a k)) =
        fromBlocks (∑ k, a k) (∑ k, b k) (∑ k, b k) (∑ k, a k) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.sum_apply]
  have block (p n : κ → Matrix ι ι R) : casimir (fun k => fromBlocks (p k) (n k) (n k) (p k)) =
      ∑ k, fromBlocks (p k*(p k)ᵀ+n k*(n k)ᵀ) (p k*(n k)ᵀ+n k*(p k)ᵀ)
        (p k*(n k)ᵀ+n k*(p k)ᵀ) (p k*(p k)ᵀ+n k*(n k)ᵀ) := by
    unfold casimir
    apply Finset.sum_congr rfl
    intro k _
    rw [fromBlocks_transpose,fromBlocks_multiply]
    congr 1 <;> abel
  have px : casimir (fun k => P k+N k) = (∑ k, X k)+(∑ k, Y k) := by
    rw [← Finset.sum_add_distrib]
    unfold casimir
    apply Finset.sum_congr rfl
    intro k _
    simp only [X,Y,Matrix.transpose_add,add_mul,mul_add]
    abel
  have nx : casimir (fun k => P k-N k) = (∑ k, X k)-(∑ k, Y k) := by
    rw [← Finset.sum_sub_distrib]
    unfold casimir
    apply Finset.sum_congr rfl
    intro k _
    simp only [X,Y,Matrix.transpose_sub,sub_mul,mul_sub]
    abel
  have even := block P N
  change _ = ∑ k, fromBlocks (X k) (Y k) (Y k) (X k) at even
  have odd : casimir (fun k => fromBlocks (N k) (P k) (P k) (N k)) =
      ∑ k, fromBlocks (X k) (Y k) (Y k) (X k) := by
    rw [block]
    exact Finset.sum_congr rfl fun k _ => by simp [X,Y,add_comm]
  constructor
  · rw [even,sumBlocks,exchange_charpoly,px,nx]
  rw [even,odd,sumBlocks,Matrix.fromBlocks_add,exchange_charpoly,px,nx]
  congr 2 <;> simp only [two_smul] <;> abel

/-- The full cover Casimir has doubled ordinary and signed eigenvalues. -/
theorem double_cover_charpoly (P N : κ → Matrix ι ι R) :
    (casimir (fun k => fromBlocks (P k) (N k) (N k) (P k)) +
     casimir (fun k => fromBlocks (N k) (P k) (P k) (N k))).charpoly =
      (2 • casimir (fun k => P k+N k)).charpoly *
      (2 • casimir (fun k => P k-N k)).charpoly := (cover_charpolys P N).2

end CatLib.CasimirSignBlocks
