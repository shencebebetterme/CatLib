/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Burau/ReducedVector, Burau/BigelowKernel.
-/
module

public import CatLib.BraidGroup.Words
public import CatLib.BraidGroup.Burau.Reduction
public import CatLib.BraidGroup.Burau.Basic
public import CatLib.BraidGroup.Hurwitz
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

/-!
# Computing with reduced Burau matrices on integer coefficient lists

A row vector whose entries are polynomials in the parameter `x` with integer coefficients is
stored as a list of coefficient lists, lowest degree first. Right multiplication by the reduced
Burau matrix of a letter changes one entry by sums and shifts; for a negative letter the result
is multiplied by `x` so that it stays polynomial. This gives a computation that the kernel can
carry out on lists of integers, with a soundness theorem for the image of a braid word under
any homomorphism with the reduced Burau matrices as images of the generators.

* `Burau.polyAt`: the value of a coefficient list at `x`.
* `Burau.redRun`: the action of a word on a row vector, the first letter first.
* `Burau.pow_smul_vecMul_mk`: soundness of `redRun`.
-/

namespace CatLib.Burau

open Matrix

variable {R : Type*} [CommRing R]

/-- The value at `x` of a list of integer coefficients, lowest degree first. -/
def polyAt (x : R) : List ℤ → R
  | [] => 0
  | a :: p => (a : R) + x * polyAt x p

/-- The entrywise sum of two coefficient lists. -/
def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Whether two coefficient lists agree up to trailing zeros. -/
def polyEqv (p q : List ℤ) : Bool := (polyAdd p (q.map Neg.neg)).all (· == 0)

/-- The value of a sum of coefficient lists. -/
theorem polyAt_polyAdd (x : R) : ∀ p q : List ℤ, polyAt x (polyAdd p q) = polyAt x p + polyAt x q
  | [], _ => by simp [polyAdd, polyAt]
  | _ :: _, [] => by simp [polyAdd, polyAt]
  | a :: p, b :: q => by
    simp only [polyAdd, polyAt, polyAt_polyAdd x p q, Int.cast_add]
    ring

/-- The value of a negated coefficient list. -/
theorem polyAt_map_neg (x : R) (p : List ℤ) : polyAt x (p.map Neg.neg) = -polyAt x p := by
  induction p with
  | nil => simp [polyAt]
  | cons a p ih =>
    simp only [List.map_cons, polyAt, ih, Int.cast_neg]
    ring

/-- A list of zeros has the value zero. -/
theorem polyAt_eq_zero_of_forall (x : R) {p : List ℤ} (h : ∀ a ∈ p, a = 0) : polyAt x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp [polyAt, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Lists that agree up to trailing zeros have the same value. -/
theorem polyAt_eq_of_polyEqv (x : R) (p q : List ℤ) (h : polyEqv p q = true) :
    polyAt x p = polyAt x q := by
  have h1 := polyAt_eq_zero_of_forall x (p := polyAdd p (q.map Neg.neg))
    (by simpa [polyEqv] using h)
  rwa [polyAt_polyAdd, polyAt_map_neg, add_neg_eq_zero] at h1

/-- What a letter does to the entries that it does not change: a negative letter multiplies
them by `x`. -/
def redKeep (s : Bool) (a : List ℤ) : List ℤ := bif s then a else 0 :: a

/-- The new entry in the place of a letter from the entries before it, in it and after it. -/
def redNew (s : Bool) (prev a next : List ℤ) : List ℤ :=
  (polyAdd (polyAdd (0 :: prev) (bif s then 0 :: a else a)) next).map Neg.neg

/-- The action of the letter `(i, s)` on a row vector that is preceded by the entry `prev`. -/
def redAt (s : Bool) : List ℤ → ℕ → List (List ℤ) → List (List ℤ)
  | prev, 0, a :: l => redNew s prev a (l.headD []) :: l.map (redKeep s)
  | _, i + 1, a :: l => redKeep s a :: redAt s a i l
  | _, _, [] => []

/-- The action of a word on a row vector, the first letter first. -/
def redRun (w : List (ℕ × Bool)) (L : List (List ℤ)) : List (List ℤ) :=
  w.foldl (fun L a => redAt a.2 [] a.1 L) L

/-- A letter does not change the length of a row vector. -/
theorem length_redAt (s : Bool) :
    ∀ (prev : List ℤ) (i : ℕ) (L : List (List ℤ)), (redAt s prev i L).length = L.length
  | _, 0, _ :: _ => by simp [redAt]
  | _, 0, [] => rfl
  | _, _ + 1, [] => rfl
  | _, i + 1, a :: l => by simp [redAt, length_redAt s a i l]

/-- The value of an unchanged entry. -/
theorem polyAt_redKeep (x : R) (s : Bool) (a : List ℤ) :
    polyAt x (redKeep s a) = (bif s then 1 else x) * polyAt x a := by
  cases s <;> simp [redKeep, polyAt]

/-- The value of the changed entry. -/
theorem polyAt_redNew (x : R) (s : Bool) (prev a next : List ℤ) :
    polyAt x (redNew s prev a next) =
      -x * polyAt x prev - (bif s then x else 1) * polyAt x a - polyAt x next := by
  cases s <;> simp [redNew, polyAt, polyAt_map_neg, polyAt_polyAdd] <;> ring

/-- The values of the entries after the action of a letter. -/
theorem polyAt_getD_redAt (x : R) (s : Bool) :
    ∀ (prev : List ℤ) (i : ℕ) (L : List (List ℤ)), i < L.length → ∀ j : ℕ,
      polyAt x ((redAt s prev i L).getD j []) =
        if j = i then
          -x * polyAt x (if i = 0 then prev else L.getD (i - 1) []) -
            (bif s then x else 1) * polyAt x (L.getD i []) - polyAt x (L.getD (i + 1) [])
        else (bif s then 1 else x) * polyAt x (L.getD j [])
  | prev, 0, a :: l, _, j => by
    match j with
    | 0 =>
      simp only [redAt, List.getD_cons_zero, polyAt_redNew, ite_true, List.getD_cons_succ]
      cases l <;> simp
    | j + 1 =>
      rcases lt_or_ge j l.length with hj | hj
      · simp [redAt, List.getD, hj, polyAt_redKeep]
      · simp [redAt, List.getD, hj, polyAt]
  | _, _, [], h, _ => by simp at h
  | prev, i + 1, a :: l, h, j => by
    have ih := polyAt_getD_redAt x s a i l (by simpa using h)
    match j with
    | 0 => simp [redAt, polyAt_redKeep]
    | j + 1 =>
      simp only [redAt, List.getD_cons_succ, ih j, Nat.add_right_cancel_iff]
      rcases i with _ | i <;> simp

variable {k : ℕ}

/-- The row vector with the entries given by a list of coefficient lists, padded by zeros. -/
def polyVec (x : R) (L : List (List ℤ)) : Fin k → R := fun j => polyAt x (L.getD j.val [])

/-- An entry of a row vector times the reduced Burau matrix of a generator. -/
theorem vecMul_reducedMat (x : R) (i j : Fin k) (v : Fin k → R) :
    (v ᵥ* reducedMat x i) j =
      if j = i then
        -x * (if h : i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩) - x * v i -
          (if h : i.val + 1 < k then v ⟨i.val + 1, h⟩ else 0)
      else v j := by
  rw [Matrix.vecMul, dotProduct]
  rcases eq_or_ne j i with rfl | hji
  · rw [ite_eq_left rfl]
    have h : ∀ l : Fin k, v l * reducedMat x j l j =
        (if l.val + 1 = j.val then -x * v l else 0) + (if l = j then -x * v l else 0) +
          (if l.val = j.val + 1 then -v l else 0) := by
      intro l
      simp only [reducedMat, Matrix.of_apply, ite_true, Fin.ext_iff]
      split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have h1 : ∑ l : Fin k, (if l.val + 1 = j.val then -x * v l else 0) =
        -x * (if h : j.val = 0 then 0 else v ⟨j.val - 1, by omega⟩) := by
      by_cases h0 : j.val = 0
      · rw [dite_eq_left h0, mul_zero]
        exact Finset.sum_eq_zero fun l _ => ite_eq_right (by omega)
      · rw [dite_eq_right h0, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
        · exact ite_eq_left (show j.val - 1 + 1 = j.val by omega)
        · exact fun l _ hl => ite_eq_right fun e => hl (Fin.ext (show l.val = j.val - 1 by omega))
        · simp
    have h2 : ∑ l : Fin k, (if l.val = j.val + 1 then -v l else 0) =
        -(if h : j.val + 1 < k then v ⟨j.val + 1, h⟩ else 0) := by
      by_cases h0 : j.val + 1 < k
      · rw [dite_eq_left h0, Finset.sum_eq_single ⟨j.val + 1, h0⟩]
        · exact ite_eq_left rfl
        · exact fun l _ hl => ite_eq_right fun e => hl (Fin.ext e)
        · simp
      · rw [dite_eq_right h0, neg_zero]
        exact Finset.sum_eq_zero fun l _ => ite_eq_right (by have := l.isLt; omega)
    rw [h1, h2]
    ring
  · simp [reducedMat, hji]

/-- A row vector whose entries at and next to the place of a generator vanish is fixed by its
reduced Burau matrix. -/
theorem vecMul_reducedMat_of_eq_zero (x : R) (i : Fin k) (v : Fin k → R)
    (hv : ∀ l : Fin k, l.val ≤ i.val + 1 → v l = 0) : v ᵥ* reducedMat x i = v := by
  funext j
  rw [vecMul_reducedMat]
  by_cases hj : j = i
  · rw [ite_eq_left hj, hj, hv i (by omega)]
    split_ifs with h0 h1 h1
    · rw [hv ⟨i.val + 1, h1⟩ le_rfl]
      ring
    · ring
    · rw [hv ⟨i.val + 1, h1⟩ le_rfl, hv ⟨i.val - 1, by omega⟩ (by simp only; omega)]
      ring
    · rw [hv ⟨i.val - 1, by omega⟩ (by simp only; omega)]
      ring
  · rw [ite_eq_right hj]

/-- An entry beyond the end of a list is zero. -/
theorem polyAt_getD_of_length_le (x : R) (L : List (List ℤ)) {l : ℕ} (h : L.length ≤ l) :
    polyAt x (L.getD l []) = 0 := by
  simp [List.getD, List.getElem?_eq_none h, polyAt]

/-- A positive letter: one step of `redRun` is multiplication by the reduced Burau matrix. -/
theorem polyVec_redAt_true (x : R) (i : Fin k) (L : List (List ℤ)) (hi : i.val < L.length)
    (hL : L.length ≤ k) :
    polyVec x (redAt true [] i.val L) = (polyVec x L : Fin k → R) ᵥ* reducedMat x i := by
  funext j
  rw [vecMul_reducedMat]
  simp only [polyVec, polyAt_getD_redAt x true [] i.val L hi, Bool.cond_true, one_mul, Fin.ext_iff]
  by_cases hj : j.val = i.val
  · simp only [hj, ite_true]
    split_ifs with h0 h1 h1
    · simp [polyAt]
    · rw [polyAt_getD_of_length_le x L (show L.length ≤ i.val + 1 by omega)]
      simp [polyAt]
    · rfl
    · rw [polyAt_getD_of_length_le x L (show L.length ≤ i.val + 1 by omega)]
  · simp [hj]

/-- A negative letter: one step of `redRun`, multiplied by the reduced Burau matrix of the
generator, gives back the vector times `x`. -/
theorem polyVec_redAt_false (x : R) (i : Fin k) (L : List (List ℤ)) (hi : i.val < L.length)
    (hL : L.length ≤ k) :
    (polyVec x (redAt false [] i.val L) : Fin k → R) ᵥ* reducedMat x i = x • polyVec x L := by
  funext j
  rw [vecMul_reducedMat]
  simp only [polyVec, polyAt_getD_redAt x false [] i.val L hi, Bool.cond_false, one_mul, Fin.ext_iff,
    Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.val = i.val
  · simp only [hj, ite_true]
    have hz : ¬i.val + 1 < k → polyAt x (L.getD (i.val + 1) []) = 0 := fun h =>
      polyAt_getD_of_length_le x L (by omega)
    split_ifs with h0 h1 h1 <;> try omega
    all_goals try simp only [polyAt, mul_zero, sub_zero]
    all_goals first | ring1 | (rw [hz (by assumption)]; ring1)
  · simp [hj]

variable {n : ℕ}

/-- The first letter of a word is the first factor of its braid. -/
theorem mk_mk_cons (i : Fin (n - 1)) (s : Bool) (w : List (Fin (n - 1) × Bool)) :
    CatLib.ArtinBraid.GroupOn.mk n (FreeGroup.mk ((i, s) :: w)) =
      (bif s then CatLib.ArtinBraid.GroupOn.σ i else (CatLib.ArtinBraid.GroupOn.σ i)⁻¹) *
        CatLib.ArtinBraid.GroupOn.mk n (FreeGroup.mk w) := by
  have h : (FreeGroup.mk ((i, s) :: w) : FreeGroup (Fin (n - 1))) =
      FreeGroup.mk [(i, s)] * FreeGroup.mk w := rfl
  rw [h, map_mul]
  cases s <;> rfl

/-- **Soundness of `redRun`.** For a homomorphism sending the generators to reduced Burau
matrices, a row vector times the image of the braid of a word, times `x` to the number of
negative letters, is computed by `redRun`. -/
theorem pow_smul_vecMul_mk (x : R)
    (ρ : CatLib.ArtinBraid.GroupOn n →* (Matrix (Fin (n - 1)) (Fin (n - 1)) R)ˣ)
    (hρ : ∀ i : Fin (n - 1), (ρ (CatLib.ArtinBraid.GroupOn.σ i)).val = reducedMat x i)
    (w : List (Fin (n - 1) × Bool)) (L : List (List ℤ)) (hL : L.length ≤ n - 1)
    (hw : ∀ a ∈ w, a.1.val < L.length) :
    (x ^ w.countP (fun a => !a.2)) •
        ((polyVec x L : Fin (n - 1) → R) ᵥ* (ρ (CatLib.ArtinBraid.GroupOn.mk n (FreeGroup.mk w))).val) =
      polyVec x (redRun (w.map fun a => (a.1.val, a.2)) L) := by
  induction w generalizing L with
  | nil =>
    have h : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := rfl
    simp [redRun, h]
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    have hi : i.val < L.length := hw (i, s) List.mem_cons_self
    have hrun : redRun (((i, s) :: w).map fun a => (a.1.val, a.2)) L =
        redRun (w.map fun a => (a.1.val, a.2)) (redAt s [] i.val L) := rfl
    rw [hrun, ← ih (redAt s [] i.val L) (by rw [length_redAt]; exact hL)
      fun b hb => by rw [length_redAt]; exact hw b (List.mem_cons_of_mem _ hb),
      mk_mk_cons, map_mul, Units.val_mul, ← Matrix.vecMul_vecMul]
    cases s
    · have h2 : (ρ (CatLib.ArtinBraid.GroupOn.σ i)).val * (ρ (CatLib.ArtinBraid.GroupOn.σ i)⁻¹).val = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      have h1 : (polyVec x (redAt false [] i.val L) : Fin (n - 1) → R) =
          x • ((polyVec x L : Fin (n - 1) → R) ᵥ* (ρ (CatLib.ArtinBraid.GroupOn.σ i)⁻¹).val) := by
        rw [← Matrix.smul_vecMul, ← polyVec_redAt_false x i L hi hL, ← hρ, Matrix.vecMul_vecMul,
          h2, Matrix.vecMul_one]
      simp only [Bool.cond_false, List.countP_cons, Bool.not_false, ite_true, pow_succ, mul_smul]
      rw [h1, Matrix.smul_vecMul]
    · simp only [Bool.cond_true, List.countP_cons, Bool.not_true, Bool.false_eq_true, ite_false,
        add_zero]
      rw [polyVec_redAt_true x i L hi hL, hρ]

end CatLib.Burau

/-!
# An explicit non-trivial braid in the kernel of the reduced Burau representation

Bigelow gives two braids of five strands, `A = ψ₁⁻¹ σ₄ ψ₁` and
`B = ψ₂⁻¹ σ₄ σ₃ σ₂ σ₁² σ₂ σ₃ σ₄ ψ₂` with `ψ₁ = σ₃⁻¹ σ₂ σ₁² σ₂ σ₄³ σ₃ σ₂` and
`ψ₂ = σ₄⁻¹ σ₃ σ₂ σ₁⁻² σ₂ σ₁² σ₂² σ₁ σ₄⁵`, that do not commute although their reduced Burau
matrices do. Read on any number `n ≥ 5` of strands they still have these two properties:

* the matrices commute, by a computation with integer coefficient lists on the rows `0, …, 4`
  (`Burau.reducedBurau_bigelow_comm`); the other rows are those of the identity matrix;
* the braids do not commute, as the Hurwitz action of the two products on five elements of the
  dihedral group of order six differs (`Burau.bigelow_not_comm`).

* `Burau.exists_ne_one_reducedBurau_eq_one`: the resulting element of the kernel for `n ≥ 5`.
-/

namespace CatLib.Burau

open Matrix LaurentPolynomial CatLib.ArtinBraid.GroupOn

/-- Bigelow's word `A = ψ₁⁻¹ σ₄ ψ₁`, with the generators numbered from `0`. -/
def bigelowA : List (Fin 4 × Bool) :=
  [(1, false), (2, false), (3, false), (3, false), (3, false), (1, false), (0, false), (0, false),
   (1, false), (2, true), (3, true), (2, false), (1, true), (0, true), (0, true), (1, true),
   (3, true), (3, true), (3, true), (2, true), (1, true)]

/-- Bigelow's word `B = ψ₂⁻¹ σ₄ σ₃ σ₂ σ₁² σ₂ σ₃ σ₄ ψ₂`, with the generators numbered from `0`. -/
def bigelowB : List (Fin 4 × Bool) :=
  [(3, false), (3, false), (3, false), (3, false), (3, false), (0, false), (1, false), (1, false),
   (0, false), (0, false), (1, false), (0, true), (0, true), (1, false), (2, false), (3, true),
   (3, true), (2, true), (1, true), (0, true), (0, true), (1, true), (2, true), (3, true),
   (3, false), (2, true), (1, true), (0, false), (0, false), (1, true), (0, true), (0, true),
   (1, true), (1, true), (0, true), (3, true), (3, true), (3, true), (3, true), (3, true)]

variable {n : ℕ}

/-- A word on the first four generators, read on `n ≥ 5` strands. -/
def castWord (hn : 5 ≤ n) (w : List (Fin 4 × Bool)) : List (Fin (n - 1) × Bool) :=
  w.map fun a => (Fin.castLE (by omega) a.1, a.2)

/-- The letters of a word on the first four generators have the same numbers on `n` strands. -/
theorem map_val_castWord (hn : 5 ≤ n) (w : List (Fin 4 × Bool)) :
    (castWord hn w).map (fun a => (a.1.val, a.2)) = w.map fun a => (a.1.val, a.2) := by
  simp [castWord, Function.comp_def]

/-- Reading a word on more strands keeps the number of negative letters. -/
theorem countP_castWord (hn : 5 ≤ n) (w : List (Fin 4 × Bool)) :
    (castWord hn w).countP (fun a => !a.2) = w.countP (fun a => !a.2) := by
  simp [castWord, List.countP_map, Function.comp_def]

/-- The row vector with entry `1` in the place `j` of `N` places, as coefficient lists. -/
def unitRow (N j : ℕ) : List (List ℤ) := (List.range N).map fun l => if l = j then [1] else []

/-- The two products of Bigelow's words have the same rows in `N` places, for `N = 4` and
`N = 5`, after clearing the negative powers of the parameter. -/
theorem redRun_bigelow_eqv : ∀ N ∈ [4, 5], ∀ j < N, ∀ l < N,
    polyEqv ((redRun ((bigelowA ++ bigelowB).map fun a => (a.1.val, a.2)) (unitRow N j)).getD l [])
      ((redRun ((bigelowB ++ bigelowA).map fun a => (a.1.val, a.2)) (unitRow N j)).getD l []) =
      true := by
  decide +kernel

/-- A row vector given by a list has no entries beyond the list. -/
theorem polyAt_getD_redRun {R : Type*} [CommRing R] (x : R) (w : List (ℕ × Bool))
    (L : List (List ℤ)) {l : ℕ} (h : L.length ≤ l) :
    polyAt x ((redRun w L).getD l []) = 0 := by
  induction w generalizing L with
  | nil => exact polyAt_getD_of_length_le x L h
  | cons a w ih => exact ih (redAt a.2 [] a.1 L) (by rw [length_redAt]; exact h)

/-- Bigelow's two products have the same reduced Burau matrix on `n ≥ 5` strands. -/
theorem reducedBurau_bigelow_comm (hn : 5 ≤ n) :
    reducedBurau n (mk n (FreeGroup.mk (castWord hn (bigelowA ++ bigelowB)))) =
      reducedBurau n (mk n (FreeGroup.mk (castWord hn (bigelowB ++ bigelowA)))) := by
  have hρ : ∀ i : Fin (n - 1), (reducedBurau n (σ i)).val = reducedMat (T 1) i := fun i => by
    rw [reducedBurau, lift_σ, IsUnit.unit_spec, reducedGeneratorMatrix]
  refine Units.ext (Matrix.ext fun j l => ?_)
  suffices h : Pi.single j 1 ᵥ* (reducedBurau n
        (mk n (FreeGroup.mk (castWord hn (bigelowA ++ bigelowB))))).val =
      Pi.single j 1 ᵥ* (reducedBurau n
        (mk n (FreeGroup.mk (castWord hn (bigelowB ++ bigelowA))))).val by
    simpa [Matrix.single_one_vecMul] using congrFun h l
  rcases lt_or_ge j.val 5 with hj | hj
  · obtain ⟨N, hN, hNn, hjN⟩ : ∃ N ∈ [4, 5], N ≤ n - 1 ∧ j.val < N := by
      rcases eq_or_lt_of_le hn with h5 | h5
      · exact ⟨4, by simp, by omega, by omega⟩
      · exact ⟨5, by simp, by omega, hj⟩
    have hN4 : 4 ≤ N := by simp at hN; omega
    have hlen : (unitRow N j.val).length = N := by simp [unitRow]
    have hmem : ∀ w : List (Fin 4 × Bool), ∀ a ∈ castWord hn w,
        a.1.val < (unitRow N j.val).length := by
      intro w a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      have := b.1.isLt
      simp only [hlen, Fin.val_castLE]
      omega
    have hunit : (polyVec (T 1) (unitRow N j.val) : Fin (n - 1) → LaurentPolynomial ℤ) =
        Pi.single j 1 := by
      funext p
      rcases eq_or_ne p j with rfl | hp
      · simp [polyVec, unitRow, List.getD, hjN, polyAt]
      · have hp' : p.val ≠ j.val := fun e => hp (Fin.ext e)
        rcases lt_or_ge p.val N with hpN | hpN
        · simp [polyVec, unitRow, List.getD, hpN, hp, hp', polyAt]
        · rw [polyVec, polyAt_getD_of_length_le (T 1 : LaurentPolynomial ℤ) _
            (le_of_eq_of_le hlen hpN), Pi.single_eq_of_ne hp]
    have e1 := pow_smul_vecMul_mk (T 1 : LaurentPolynomial ℤ) (reducedBurau n) hρ
      (castWord hn (bigelowA ++ bigelowB)) (unitRow N j.val) (by omega) (hmem _)
    have e2 := pow_smul_vecMul_mk (T 1 : LaurentPolynomial ℤ) (reducedBurau n) hρ
      (castWord hn (bigelowB ++ bigelowA)) (unitRow N j.val) (by omega) (hmem _)
    rw [hunit, map_val_castWord, countP_castWord, List.countP_append] at e1
    rw [hunit, map_val_castWord, countP_castWord, List.countP_append, Nat.add_comm] at e2
    have hu : IsUnit ((T 1 : LaurentPolynomial ℤ) ^
        (bigelowA.countP (fun a => !a.2) + bigelowB.countP (fun a => !a.2))) :=
      (isUnit_T 1).pow _
    refine hu.smul_left_cancel.1 ?_
    rw [e1, e2]
    funext p
    rcases lt_or_ge p.val N with hpN | hpN
    · exact polyAt_eq_of_polyEqv _ _ _ (redRun_bigelow_eqv N hN j.val hjN p.val hpN)
    · simp only [polyVec, polyAt_getD_redRun (T 1 : LaurentPolynomial ℤ) _ _
        (le_of_eq_of_le hlen hpN)]
  · have key : ∀ w : List (Fin 4 × Bool),
        (Pi.single j 1 : Fin (n - 1) → LaurentPolynomial ℤ) ᵥ*
          (reducedBurau n (mk n (FreeGroup.mk (castWord hn w)))).val = Pi.single j 1 := by
      intro w
      induction w with
      | nil =>
        have h : (FreeGroup.mk (castWord hn [])) = 1 := rfl
        simp [h]
      | cons a w ih =>
        have hfix : (Pi.single j 1 : Fin (n - 1) → LaurentPolynomial ℤ) ᵥ*
            (reducedBurau n (σ (Fin.castLE (by omega) a.1))).val = Pi.single j 1 := by
          rw [hρ]
          refine vecMul_reducedMat_of_eq_zero _ _ _ fun l hl => Pi.single_eq_of_ne ?_ _
          rintro rfl
          have := a.1.isLt
          simp only [Fin.val_castLE] at hl
          omega
        obtain ⟨i, s⟩ := a
        rw [show castWord hn ((i, s) :: w) = (Fin.castLE (by omega) i, s) :: castWord hn w
          from rfl, mk_mk_cons, map_mul, Units.val_mul, ← Matrix.vecMul_vecMul]
        suffices h : (Pi.single j 1 : Fin (n - 1) → LaurentPolynomial ℤ) ᵥ*
            (reducedBurau n (bif s then σ (Fin.castLE (by omega) i)
              else (σ (Fin.castLE (by omega) i))⁻¹)).val = Pi.single j 1 by
          rw [h, ih]
        cases s
        · rw [Bool.cond_false]
          conv_lhs => rw [← hfix]
          rw [Matrix.vecMul_vecMul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
            Units.val_one, Matrix.vecMul_one]
        · exact hfix
    rw [key, key]

/-- The tuple of elements of the dihedral group of order six that tells Bigelow's products
apart. -/
def bigelowTuple : List (DihedralGroup 3) :=
  [1, DihedralGroup.sr 0, DihedralGroup.sr 0, DihedralGroup.sr 0, DihedralGroup.sr 2]

/-- The two products of Bigelow's words act differently on `bigelowTuple`. -/
theorem hurwitzRun_bigelow_ne :
    CatLib.ArtinBraid.hurwitzRun ((bigelowA ++ bigelowB).map fun a => (a.1.val, a.2)) bigelowTuple ≠
      CatLib.ArtinBraid.hurwitzRun ((bigelowB ++ bigelowA).map fun a => (a.1.val, a.2)) bigelowTuple := by
  decide +kernel

/-- Bigelow's two braids do not commute on any number `n ≥ 5` of strands. -/
theorem bigelow_not_comm (hn : 5 ≤ n) :
    mk n (FreeGroup.mk (castWord hn (bigelowA ++ bigelowB))) ≠
      mk n (FreeGroup.mk (castWord hn (bigelowB ++ bigelowA))) := by
  have hmem : ∀ w : List (Fin 4 × Bool), ∀ a ∈ castWord hn w,
      a.1.val + 1 < bigelowTuple.length := by
    intro w a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
    have := b.1.isLt
    simp only [bigelowTuple, List.length_cons, List.length_nil, Fin.val_castLE]
    omega
  refine mk_mk_ne_of_hurwitzRun_ne _ _ bigelowTuple (hmem _) (hmem _) ?_
  rw [map_val_castWord, map_val_castWord]
  exact hurwitzRun_bigelow_ne

/-- **The reduced Burau representation is not faithful on five or more strands**: the commutator
of Bigelow's two braids is not trivial and has the identity as its matrix. -/
theorem exists_ne_one_reducedBurau_eq_one (hn : 5 ≤ n) :
    ∃ β : CatLib.ArtinBraid.GroupOn n, β ≠ 1 ∧ reducedBurau n β = 1 :=
  ⟨mk n (FreeGroup.mk (castWord hn (bigelowA ++ bigelowB))) *
      (mk n (FreeGroup.mk (castWord hn (bigelowB ++ bigelowA))))⁻¹,
    fun h => bigelow_not_comm hn (mul_inv_eq_one.1 h),
    by rw [map_mul, map_inv, reducedBurau_bigelow_comm hn, mul_inv_cancel]⟩

end CatLib.Burau
