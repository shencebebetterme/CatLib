/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Burau/Reduced.
-/
module

public import CatLib.BraidGroup.Burau.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The reduced Burau representation

The matrix of signed differences of neighbouring coordinates conjugates the Burau matrices
with parameters `x`, `1` into matrices with a block of size `n`, a last row and the entry `1`
in the last diagonal place. The blocks of the generators are the matrices of the reduced
Burau representation, in the form of Birman and Brendle: the identity matrix, except for the
column `i`, which has `-x` in the rows `i - 1`, `i` and `-1` in the row `i + 1`. From this the
reduced matrices satisfy the braid relations.

## Main definitions

* `Burau.lowerBlock`: the matrix with a block `A`, a last row `r` and the entry `1`.
* `Burau.diffMat`: the matrix of signed differences.
* `Burau.reducedMat`: the reduced Burau matrix of a generator.

## Main statements

* `Burau.diffMat_mul_blockMat`: the intertwining relation for a generator.
* `Burau.reducedMat_comm`, `Burau.reducedMat_braid`, `Burau.isUnit_reducedMat`: the reduced
  matrices define a representation.
-/

namespace CatLib.Burau

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix with the block `A` in the first `n` rows and columns, the row `r` below it, the
entry `1` in the last diagonal place and `0` in the rest of the last column. -/
def lowerBlock (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun p q => Fin.lastCases (Fin.lastCases 1 r q)
    (fun i => Fin.lastCases 0 (fun j => A i j) q) p

/-- The upper left block of `lowerBlock A r` is `A`. -/
theorem lowerBlock_castSucc_castSucc (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R)
    (i j : Fin n) : lowerBlock A r i.castSucc j.castSucc = A i j := by
  simp [lowerBlock]

/-- The last column of `lowerBlock A r` vanishes above the diagonal. -/
theorem lowerBlock_castSucc_last (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) (i : Fin n) :
    lowerBlock A r i.castSucc (Fin.last n) = 0 := by
  simp [lowerBlock]

/-- The last row of `lowerBlock A r` is `r`, left of the diagonal. -/
theorem lowerBlock_last_castSucc (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) (j : Fin n) :
    lowerBlock A r (Fin.last n) j.castSucc = r j := by
  simp [lowerBlock]

/-- The last diagonal entry of `lowerBlock A r` is `1`. -/
theorem lowerBlock_last_last (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) :
    lowerBlock A r (Fin.last n) (Fin.last n) = 1 := by
  simp [lowerBlock]

/-- The action of `lowerBlock A r` on a vector: `A` acts on the first coordinates, and the
last coordinate `a` becomes `r ⬝ᵥ v + a`. -/
theorem lowerBlock_mulVec_snoc (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) (v : Fin n → R)
    (a : R) :
    lowerBlock A r *ᵥ (Fin.snoc v a : Fin (n + 1) → R) = Fin.snoc (A *ᵥ v) (r ⬝ᵥ v + a) := by
  funext p
  induction p using Fin.lastCases with
  | last =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, lowerBlock_last_castSucc,
      lowerBlock_last_last]
  | cast i =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, lowerBlock_castSucc_castSucc,
      lowerBlock_castSucc_last]

/-- Two square matrices of size `n + 1` that act in the same way on all vectors, written with
their last coordinate apart, are equal. -/
theorem ext_mulVec_snoc {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : ∀ (v : Fin n → R) (a : R), A *ᵥ (Fin.snoc v a : Fin (n + 1) → R) = B *ᵥ Fin.snoc v a) :
    A = B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Fin.snoc_init_self v]
  exact h _ _

/-- The product of two matrices of the form `lowerBlock`. -/
theorem lowerBlock_mul (A A' : Matrix (Fin n) (Fin n) R) (r r' : Fin n → R) :
    lowerBlock A r * lowerBlock A' r' = lowerBlock (A * A') (r ᵥ* A' + r') := by
  apply ext_mulVec_snoc
  intro v a
  rw [← Matrix.mulVec_mulVec, lowerBlock_mulVec_snoc, lowerBlock_mulVec_snoc,
    lowerBlock_mulVec_snoc, Matrix.mulVec_mulVec, add_dotProduct, Matrix.dotProduct_mulVec,
    add_assoc]

/-- The identity matrix has the form `lowerBlock`. -/
theorem lowerBlock_one : lowerBlock (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  apply ext_mulVec_snoc
  intro v a
  rw [lowerBlock_mulVec_snoc, Matrix.one_mulVec, Matrix.one_mulVec, zero_dotProduct, zero_add]

/-- The upper left block of `lowerBlock A r`, as a submatrix. -/
theorem lowerBlock_submatrix (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) :
    (lowerBlock A r).submatrix Fin.castSucc Fin.castSucc = A :=
  Matrix.ext fun i j => lowerBlock_castSucc_castSucc A r i j

/-- The determinant of `lowerBlock A r` is the determinant of `A`. -/
theorem det_lowerBlock (A : Matrix (Fin n) (Fin n) R) (r : Fin n → R) :
    (lowerBlock A r).det = A.det := by
  rw [Matrix.det_succ_column _ (Fin.last n), Fin.sum_univ_castSucc,
    Finset.sum_eq_zero (fun i _ => by rw [lowerBlock_castSucc_last, mul_zero, zero_mul]),
    zero_add, lowerBlock_last_last, Fin.succAbove_last, lowerBlock_submatrix]
  simp

/-- The matrix of signed differences of neighbouring coordinates: its row `k < n` is
`(-1) ^ k` times the difference of the coordinates `k + 1` and `k`, and its last row is the
last coordinate. -/
def diffMat (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun p q => Fin.lastCases (if q = Fin.last n then 1 else 0)
    (fun k => (-1) ^ k.val * ((if q = k.succ then 1 else 0) - (if q = k.castSucc then 1 else 0)))
    p

/-- The action of the matrix of signed differences on a vector. -/
theorem diffMat_mulVec (v : Fin (n + 1) → R) :
    diffMat R n *ᵥ v =
      Fin.snoc (fun k : Fin n => (-1) ^ k.val * (v k.succ - v k.castSucc)) (v (Fin.last n)) := by
  funext p
  induction p using Fin.lastCases with
  | last => simp [Matrix.mulVec, dotProduct, diffMat]
  | cast k =>
    simp [Matrix.mulVec, dotProduct, diffMat, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- The matrix of the generator `σ i` in the reduced Burau representation with parameter `x`:
the identity matrix, except for the column `i`, which has `-x` in the rows `i - 1` and `i` and
`-1` in the row `i + 1`. -/
def reducedMat (x : R) (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k l =>
    if l = i then
      (if k.val + 1 = i.val then -x else if k = i then -x else if k.val = i.val + 1 then -1
        else 0)
    else if k = l then 1 else 0

/-- The action of a reduced Burau matrix on a vector. -/
theorem reducedMat_mulVec (x : R) (i : Fin n) (c : Fin n → R) (k : Fin n) :
    (reducedMat x i *ᵥ c) k = (if k = i then 0 else c k) +
      (if k.val + 1 = i.val then -x else if k = i then -x else if k.val = i.val + 1 then -1
        else 0) * c i := by
  rw [Matrix.mulVec, dotProduct]
  have h : ∀ l : Fin n, reducedMat x i k l * c l =
      (if k = l then (if l = i then 0 else c l) else 0) +
        (if l = i then (if k.val + 1 = i.val then -x else if k = i then -x
          else if k.val = i.val + 1 then -1 else 0) * c l else 0) := by
    intro l
    simp only [reducedMat, Matrix.of_apply]
    by_cases h1 : l = i
    · simp [h1]
    · by_cases h2 : k = l
      · simp [h1, h2]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]

/-- Every vector indexed by `Fin m` is the restriction of a function on the natural numbers. -/
theorem exists_eq_comp_val {m : ℕ} (v : Fin m → R) : ∃ f : ℕ → R, v = fun p => f p.val :=
  ⟨fun j => if h : j < m then v ⟨j, h⟩ else 0, by funext p; simp⟩

/-- The matrix of signed differences intertwines the Burau matrix of a generator with the
reduced Burau matrix of the generator, extended by a last row and the entry `1`. -/
theorem diffMat_mul_blockMat (x : R) (i : Fin n) :
    diffMat R n * blockMat (n := n + 1) (block x 1) i =
      lowerBlock (reducedMat x i)
        (fun k => if k = i ∧ i.val + 1 = n then -(-1) ^ i.val else 0) * diffMat R n := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨f, rfl⟩ := exists_eq_comp_val v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, blockMat_mulVec, diffMat_mulVec,
    diffMat_mulVec, lowerBlock_mulVec_snoc]
  congr 1
  · funext k
    rw [reducedMat_mulVec]
    simp only [blockFun, block, Fin.ext_iff, lo_val, hi_val, Fin.val_succ, Fin.val_castSucc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    rcases Nat.lt_trichotomy k.val i.val with h | h | h
    · by_cases h1 : k.val + 1 = i.val
      · rw [← h1]
        split_ifs <;> first | omega | ring
      · split_ifs <;> first | omega | ring
    · rw [← h]
      split_ifs <;> first | omega | ring
    · by_cases h1 : k.val = i.val + 1
      · rw [h1]
        split_ifs <;> first | omega | ring
      · split_ifs <;> first | omega | ring
  · have hs : ((-1 : R) ^ i.val) * (-1) ^ i.val = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [dotProduct, Finset.sum_eq_single i]
    · simp only [blockFun, block, Fin.ext_iff, lo_val, hi_val, Fin.val_last, Fin.val_succ,
        Fin.val_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, true_and]
      have hlt := i.isLt
      by_cases h1 : i.val + 1 = n
      · rw [ite_eq_right (by omega), ite_eq_left h1.symm, ite_eq_left h1, h1]
        linear_combination (f n - f i.val) * hs
      · rw [ite_eq_right (by omega), ite_eq_right (fun e => h1 e.symm), ite_eq_right h1]
        ring
    · intro k _ hk
      rw [ite_eq_right (fun e => hk e.1), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- The matrix of signed differences sends the vector with all coordinates `1` to the last
basis vector. -/
theorem diffMat_mulVec_one :
    diffMat R n *ᵥ (fun _ => 1) = Pi.single (Fin.last n) 1 := by
  rw [diffMat_mulVec]
  funext p
  induction p using Fin.lastCases with
  | last => simp
  | cast k => simp [Fin.castSucc_ne_last]

/-- The determinant of the matrix of signed differences is a unit. -/
theorem isUnit_det_diffMat : IsUnit (diffMat R n).det := by
  have htri : (diffMat R n).IsUpperTriangular := by
    intro p q hqp
    have hqp' : q < p := hqp
    induction p using Fin.lastCases with
    | last =>
      simp only [diffMat, Matrix.of_apply, Fin.lastCases_last]
      exact ite_eq_right (ne_of_lt hqp')
    | cast k =>
      simp only [diffMat, Matrix.of_apply, Fin.lastCases_castSucc]
      have h1 : q ≠ k.succ := fun e => by
        rw [e] at hqp'
        exact absurd hqp' (not_lt.mpr (Fin.castSucc_lt_succ).le)
      have h2 : q ≠ k.castSucc := ne_of_lt hqp'
      rw [ite_eq_right h1, ite_eq_right h2, sub_zero, mul_zero]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]
  have hlast : diffMat R n (Fin.last n) (Fin.last n) = 1 := by
    simp [diffMat]
  have hdiag : ∀ k : Fin n, diffMat R n k.castSucc k.castSucc = -(-1) ^ k.val := by
    intro k
    simp [diffMat, Fin.castSucc_lt_succ.ne]
  rw [hlast, mul_one]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun k _ => ?_
  rw [hdiag]
  exact (isUnit_one.neg.pow k.val).neg

/-- A matrix product can be cancelled on the right by the matrix of signed differences. -/
theorem mul_diffMat_cancel {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : A * diffMat R n = B * diffMat R n) : A = B :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr isUnit_det_diffMat).mul_left_injective h

/-- Intertwining relations multiply: if `C S = L C` and `C S' = L' C`, then
`C (S S') = (L L') C`. -/
theorem intertwine_mul {m : ℕ} {C S S' L L' : Matrix (Fin m) (Fin m) R} (h : C * S = L * C)
    (h' : C * S' = L' * C) : C * (S * S') = L * L' * C := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, h', ← Matrix.mul_assoc]

/-- The reduced Burau matrices of two generators that are not neighbours commute. -/
theorem reducedMat_comm (x : R) (i j : Fin n) (h : i.val + 2 ≤ j.val) :
    reducedMat x i * reducedMat x j = reducedMat x j * reducedMat x i := by
  have h1 := diffMat_mul_blockMat x i
  have h2 := diffMat_mul_blockMat x j
  have h3 : blockMat (n := n + 1) (block x 1) i * blockMat (n := n + 1) (block x 1) j =
      blockMat (n := n + 1) (block x 1) j * blockMat (n := n + 1) (block x 1) i :=
    blockMat_comm _ _ h
  have h4 := intertwine_mul h1 h2
  rw [h3, intertwine_mul h2 h1, lowerBlock_mul, lowerBlock_mul] at h4
  have h5 := congrArg (fun M => M.submatrix Fin.castSucc Fin.castSucc) (mul_diffMat_cancel h4)
  simp only [lowerBlock_submatrix] at h5
  exact h5.symm

/-- The reduced Burau matrices of two neighbouring generators satisfy the braid relation. -/
theorem reducedMat_braid (x : R) (i j : Fin n) (h : i.val + 1 = j.val) :
    reducedMat x i * reducedMat x j * reducedMat x i =
      reducedMat x j * reducedMat x i * reducedMat x j := by
  have h1 := diffMat_mul_blockMat x i
  have h2 := diffMat_mul_blockMat x j
  have h3 : blockMat (n := n + 1) (block x 1) i * blockMat (n := n + 1) (block x 1) j *
        blockMat (n := n + 1) (block x 1) i =
      blockMat (n := n + 1) (block x 1) j * blockMat (n := n + 1) (block x 1) i *
        blockMat (n := n + 1) (block x 1) j :=
    blockMat_block_braid _ _ h
  have h4 := intertwine_mul (intertwine_mul h1 h2) h1
  rw [h3, intertwine_mul (intertwine_mul h2 h1) h2, lowerBlock_mul, lowerBlock_mul,
    lowerBlock_mul, lowerBlock_mul] at h4
  have h5 := congrArg (fun M => M.submatrix Fin.castSucc Fin.castSucc) (mul_diffMat_cancel h4)
  simp only [lowerBlock_submatrix] at h5
  exact h5.symm

/-- The reduced Burau matrix of a generator, with an invertible parameter, is invertible. -/
theorem isUnit_reducedMat (x : Rˣ) (i : Fin n) : IsUnit (reducedMat (x : R) i) := by
  have h1 := diffMat_mul_blockMat (x : R) i
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, det_lowerBlock, mul_comm (reducedMat (x : R) i).det] at h2
  have h3 : IsUnit (blockMat (n := n + 1) (block (x : R) 1) i).det := by
    have h4 := (gen x 1 i : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ).isUnit
    rw [gen_val, Units.val_one] at h4
    exact (Matrix.isUnit_iff_isUnit_det _).mp h4
  have h5 := isUnit_det_diffMat.mul_right_injective h2
  rw [Matrix.isUnit_iff_isUnit_det, ← h5]
  exact h3

end CatLib.Burau
