/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, YangBaxter/BraidWord, Lemmas/YangBaxter/OneTangle, Lemmas/YangBaxter/WordOperator.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import CatLib.BraidGroup.BMW.TensorRep
public import CatLib.LinearAlgebra.YangBaxter.Markov
public import CatLib.LinearAlgebra.YangBaxter.SiteOperator
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# The operator of a braid word built from an `R`-matrix

Let `V` be a free module with basis `e₀, …, e_{N-1}` and let `R`, `R'` be two operators on
`V ⊗ V`, given by their matrices in the basis `e_a ⊗ e_b`.  A word in the generators of the braid
group on `m` strands and their inverses acts on the `m`-th tensor power of `V`: a generator acts
by `R` on two neighbouring tensor factors, the inverse of a generator by `R'`.  This file gives
the matrix of that operator in the basis `e_{a₀} ⊗ ⋯ ⊗ e_{a_{m-1}}`; no relation between `R` and
`R'` is needed to write it down.  State sums for link invariants built from an enhanced
Yang–Baxter operator are traces of these matrices.

## Main definitions

* `CatLib.YangBaxter.letterMatrix R R' m x`: the matrix of one letter.
* `CatLib.YangBaxter.wordMatrix R R' m w`: the matrix of a word.
* `CatLib.YangBaxter.wordExponent w`: the exponent sum of a word.
* `CatLib.YangBaxter.oneTangle R R' μ m w`: the operator on `V` left when the strands `1, …, m - 1` of
  the word are closed up through `μ` and the strand `0` stays open.
-/

namespace CatLib.YangBaxter

variable {k : Type*} [Semiring k] {N : ℕ}

/-- The matrix of one letter of a braid word on `m` strands, for operators `R` and `R'` on the
tensor square of a space with basis `e₀, …, e_{N-1}`: the letter `(i, true)` (the generator
`σ_i`) acts by `R` and the letter `(i, false)` (its inverse) by `R'` on the tensor factors `i`
and `i + 1`, and both act by the identity on the other factors.  An entry `R (c, d) (a, b)` is
the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`, and the entry of the result in row
`b` and column `a` is the coefficient of `e_{b₀} ⊗ ⋯ ⊗ e_{b_{m-1}}` in the image of
`e_{a₀} ⊗ ⋯ ⊗ e_{a_{m-1}}`. -/
def letterMatrix (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ)
    (x : Fin (m - 1) × Bool) : Matrix (Fin m → Fin N) (Fin m → Fin N) k :=
  fun b a =>
    if ∀ j : Fin m, j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → b j = a j then
      (bif x.2 then R else R') (b ⟨x.1.val, by omega⟩, b ⟨x.1.val + 1, by omega⟩)
        (a ⟨x.1.val, by omega⟩, a ⟨x.1.val + 1, by omega⟩)
    else 0

/-- The matrix of a braid word on `m` strands, for operators `R` and `R'` on the tensor square
of a space with basis `e₀, …, e_{N-1}`: the product of the matrices of its letters, in the order
of the word.  As the entry in row `b` and column `a` is the coefficient of `e_b` in the image of
`e_a`, this is the composition of the operators of the letters, the last letter acting first. -/
def wordMatrix (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) : Matrix (Fin m → Fin N) (Fin m → Fin N) k :=
  (w.map (letterMatrix R R' m)).prod

/-- The exponent sum of a braid word: the number of its letters that are generators minus the
number of its letters that are inverses of generators. -/
def wordExponent {m : ℕ} (w : List (Fin (m - 1) × Bool)) : ℤ :=
  (w.map fun x => bif x.2 then (1 : ℤ) else -1).sum

/-- The operator on `V` obtained from a braid word `w` on `m` strands by closing up all strands
but the first through an operator `μ` of `V`: the matrix of the iterated partial trace, over the
tensor factors `1, …, m - 1`, of the operator of the word composed with `1 ⊗ μ ⊗ ⋯ ⊗ μ`, which
acts first.  Its entry in row `i` and column `l` is the sum, over all labellings `b` and `a` of
the strands with `b₀ = i` and `a₀ = l`, of the entry of `wordMatrix R R' m w` in row `b` and
column `a` times the product over `j = 1, …, m - 1` of `μ (a j) (b j)`, the coefficient of
`e_{a_j}` in the image of `e_{b_j}` under `μ`. -/
def oneTangle {k : Type*} [CommSemiring k] {N : ℕ}
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (μ : Matrix (Fin N) (Fin N) k) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) : Matrix (Fin N) (Fin N) k :=
  fun i l => ∑ b : Fin m → Fin N, ∑ a : Fin m → Fin N,
    if ∀ j : Fin m, j.val = 0 → b j = i ∧ a j = l then
      wordMatrix R R' m w b a * ∏ j : Fin m, if j.val = 0 then 1 else μ (a j) (b j)
    else 0

end CatLib.YangBaxter

/-!
# Lemmas on the operator of a braid word and on its open closure

Generic facts about `CatLib.YangBaxter.wordMatrix`, `CatLib.YangBaxter.wordExponent` and
`CatLib.YangBaxter.oneTangle`: words are multiplicative, the constructions commute with ring
homomorphisms, a scalar factor of the closing operator comes out as a power, and on two strands
the operator of a word is the product of the matrices of its letters.
-/

namespace CatLib.YangBaxter

section Semiring

variable {k k' : Type*} [Semiring k] [Semiring k'] {N : ℕ}

theorem wordMatrix_nil (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ) :
    wordMatrix R R' m [] = 1 := by
  simp [wordMatrix]

theorem wordMatrix_cons (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ)
    (x : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool)) :
    wordMatrix R R' m (x :: w) = letterMatrix R R' m x * wordMatrix R R' m w := by
  simp [wordMatrix]

theorem wordMatrix_append (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ)
    (v w : List (Fin (m - 1) × Bool)) :
    wordMatrix R R' m (v ++ w) = wordMatrix R R' m v * wordMatrix R R' m w := by
  simp [wordMatrix]

theorem letterMatrix_map (φ : k →+* k') (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (m : ℕ) (x : Fin (m - 1) × Bool) :
    letterMatrix (R.map φ) (R'.map φ) m x = (letterMatrix R R' m x).map φ := by
  ext b a
  simp only [letterMatrix, Matrix.map_apply]
  split_ifs with h
  · cases x.2 <;> rfl
  · simp

theorem wordMatrix_map (φ : k →+* k') (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    wordMatrix (R.map φ) (R'.map φ) m w = (wordMatrix R R' m w).map φ := by
  induction w with
  | nil => simp [wordMatrix_nil]
  | cons x w ih => rw [wordMatrix_cons, wordMatrix_cons, ih, letterMatrix_map, Matrix.map_mul]

theorem wordExponent_nil {m : ℕ} : wordExponent ([] : List (Fin (m - 1) × Bool)) = 0 := rfl

theorem wordExponent_cons {m : ℕ} (x : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool)) :
    wordExponent (x :: w) = (bif x.2 then 1 else -1) + wordExponent w := by
  simp [wordExponent]

theorem wordExponent_append {m : ℕ} (v w : List (Fin (m - 1) × Bool)) :
    wordExponent (v ++ w) = wordExponent v + wordExponent w := by
  simp [wordExponent]

/-- The matrix of a letter on two strands is the matrix `R` or `R'`, up to the identification
of the labellings of two strands with pairs of indices. -/
theorem letterMatrix_two (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (x : Fin (2 - 1) × Bool) :
    letterMatrix R R' 2 x =
      (bif x.2 then R else R').submatrix (piFinTwoEquiv fun _ => Fin N)
        (piFinTwoEquiv fun _ => Fin N) := by
  ext b a
  obtain ⟨i, ε⟩ := x
  have hi : i.val = 0 := by omega
  have h : ∀ j : Fin 2, j.val ≠ i.val → j.val ≠ i.val + 1 → b j = a j := by
    intro j h0 h1
    exfalso
    omega
  have e0 : (⟨i.val, by omega⟩ : Fin 2) = 0 := Fin.ext hi
  have e1 : (⟨i.val + 1, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp)
  rw [letterMatrix, ite_eq_left h]
  simp only [Matrix.submatrix_apply, piFinTwoEquiv_apply, e0, e1]

/-- The matrix of a word on two strands is the product of the matrices `R` and `R'` of its
letters. -/
theorem wordMatrix_two (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (w : List (Fin (2 - 1) × Bool)) :
    wordMatrix R R' 2 w =
      ((w.map fun x => bif x.2 then R else R').prod).submatrix (piFinTwoEquiv fun _ => Fin N)
        (piFinTwoEquiv fun _ => Fin N) := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.submatrix_one_equiv]
    exact wordMatrix_nil R R' 2
  | cons x w ih =>
    rw [wordMatrix_cons, ih, letterMatrix_two, List.map_cons, List.prod_cons,
      Matrix.submatrix_mul_equiv]

end Semiring

section CommSemiring

variable {k k' : Type*} [CommSemiring k] [CommSemiring k'] {N : ℕ}

theorem oneTangle_map (φ : k →+* k') (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ : Matrix (Fin N) (Fin N) k) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    oneTangle (R.map φ) (R'.map φ) (μ.map φ) m w = (oneTangle R R' μ m w).map φ := by
  ext i l
  simp only [oneTangle, Matrix.map_apply, map_sum, wordMatrix_map]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · simp

theorem oneTangle_smul (c : k) (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ : Matrix (Fin N) (Fin N) k) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    oneTangle R R' (c • μ) m w = c ^ (m - 1) • oneTangle R R' μ m w := by
  have key : ∀ b a : Fin m → Fin N,
      (∏ j : Fin m, if j.val = 0 then (1 : k) else (c • μ) (a j) (b j)) =
        c ^ (m - 1) * ∏ j : Fin m, if j.val = 0 then (1 : k) else μ (a j) (b j) := by
    intro b a
    have h1 : ∀ j : Fin m, (if j.val = 0 then (1 : k) else (c • μ) (a j) (b j)) =
        (if j.val = 0 then 1 else c) * (if j.val = 0 then 1 else μ (a j) (b j)) := by
      intro j
      split_ifs <;> simp
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rcases m with _ | m
    · simp
    · have : (Finset.univ.filter fun j : Fin (m + 1) => ¬ j.val = 0) = Finset.univ.erase 0 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          and_true]
        exact not_congr (by rw [Fin.ext_iff]; rfl)
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  ext i l
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [oneTangle, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · ring
  · simp

/-- The open closure of the empty word on one strand is the identity. -/
theorem oneTangle_one_nil (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ : Matrix (Fin N) (Fin N) k) : oneTangle R R' μ 1 [] = 1 := by
  ext i l
  simp only [oneTangle, wordMatrix_nil]
  have h1 : ∀ b a : Fin 1 → Fin N,
      (∀ j : Fin 1, j.val = 0 → b j = i ∧ a j = l) ↔ b 0 = i ∧ a 0 = l := by
    intro b a
    constructor
    · intro h
      exact h 0 rfl
    · intro h j _
      have : j = 0 := Subsingleton.elim _ _
      subst this
      exact h
  simp only [h1, Fin.prod_univ_one, Fin.val_zero, ite_true, mul_one]
  rw [Fintype.sum_eq_single (fun _ => i), Fintype.sum_eq_single (fun _ => l)]
  · by_cases h : i = l
    · subst h
      simp
    · have : (fun _ : Fin 1 => i) ≠ fun _ => l := fun h' => h (congrFun h' 0)
      simp [h, this]
  · intro a ha
    have : a 0 ≠ l := fun h => ha (funext fun j => by rw [Subsingleton.elim j 0, h])
    simp [this]
  · intro b hb
    have : b 0 ≠ i := fun h => hb (funext fun j => by rw [Subsingleton.elim j 0, h])
    simp [this]

/-- The open closure of a word on two strands: the partial trace over the second factor of the
product of the matrices of the letters, composed with `1 ⊗ μ`. -/
theorem oneTangle_two (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ : Matrix (Fin N) (Fin N) k) (w : List (Fin (2 - 1) × Bool)) (i l : Fin N) :
    oneTangle R R' μ 2 w i l =
      ∑ j, ∑ j', ((w.map fun x => bif x.2 then R else R').prod) (i, j) (l, j') * μ j' j := by
  have h1 : ∀ b a : Fin 2 → Fin N,
      (∀ j : Fin 2, j.val = 0 → b j = i ∧ a j = l) ↔ b 0 = i ∧ a 0 = l := by
    intro b a
    constructor
    · intro h
      exact h 0 rfl
    · intro h j hj
      have : j = 0 := Fin.ext hj
      subst this
      exact h
  simp only [oneTangle, wordMatrix_two, h1, Fin.prod_univ_two, Matrix.submatrix_apply,
    piFinTwoEquiv_apply]
  simp only [Fin.val_zero, ite_true, Fin.val_one, one_ne_zero, ite_false, one_mul]
  set P := (w.map fun x => bif x.2 then R else R').prod
  rw [← (piFinTwoEquiv fun _ => Fin N).symm.sum_comp]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x y : Fin N, (∑ a : Fin 2 → Fin N,
      if x = i ∧ a 0 = l then P (x, y) (a 0, a 1) * μ (a 1) y else 0) =
      ∑ x' : Fin N, ∑ y' : Fin N, if x = i ∧ x' = l then P (x, y) (x', y') * μ y' y else 0 := by
    intro x y
    rw [← (piFinTwoEquiv fun _ => Fin N).symm.sum_comp]
    simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
    rw [Fintype.sum_prod_type]
  simp only [h2]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro x' _ hx'
      simp [hx']
    · simp
  · intro x _ hx
    simp [hx]
  · simp

end CommSemiring

end CatLib.YangBaxter

/-!
# The matrix of a braid word and the braid group representation

For a space `V` with a basis `b` indexed by `Fin N`, the pure tensors of basis vectors form a
basis of the `m`-th tensor power of `V`, indexed by the functions `Fin m → Fin N`.  In this basis
an operator of `V ⊗ V` acting on two neighbouring factors has the matrix
`CatLib.YangBaxter.letterMatrix`, and the operator that an enhanced Yang–Baxter operator attaches to the
braid of a word has the matrix `CatLib.YangBaxter.wordMatrix`.  This links the state sums written with
`wordMatrix` to the representation `CatLib.YangBaxter.EnhancedYangBaxterOperator.braidRep`.
-/

open TensorProduct

namespace CatLib.YangBaxter

variable {F : Type*} [Field F] {N : ℕ} {V : Type*} [AddCommGroup V] [Module F V]
  [Module.Finite F V] (b : Module.Basis (Fin N) F V)

/-- A function on `Fin m` with two of its values replaced is a given function exactly when the
two new values are the values of that function and the two functions agree elsewhere. -/
theorem update_update_eq_iff {m : ℕ} {α : Type*} (g f : Fin m → α) {i₀ i₁ : Fin m}
    (h : i₀ ≠ i₁) (x x₁ : α) :
    Function.update (Function.update g i₀ x) i₁ x₁ = f ↔
      (∀ j : Fin m, j ≠ i₀ → j ≠ i₁ → f j = g j) ∧ x = f i₀ ∧ x₁ = f i₁ := by
  constructor
  · rintro rfl
    refine ⟨fun j h0 h1 => ?_, ?_, ?_⟩
    · rw [Function.update_of_ne h1, Function.update_of_ne h0]
    · rw [Function.update_of_ne h, Function.update_self]
    · rw [Function.update_self]
  · rintro ⟨h2, rfl, rfl⟩
    funext j
    by_cases h1 : j = i₁
    · subst h1
      rw [Function.update_self]
    · rw [Function.update_of_ne h1]
      by_cases h0 : j = i₀
      · subst h0
        rw [Function.update_self]
      · rw [Function.update_of_ne h0, h2 j h0 h1]

/-- The matrix, in the basis of pure tensors of basis vectors, of an operator of `V ⊗ V` with
matrix `M` acting on the neighbouring factors `i`, `i + 1` of the `m`-th tensor power of `V` is
the matrix of the letter `(i, true)`. -/
theorem toMatrix_adjacentSite (m : ℕ) (i : Fin (m - 1))
    (M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) F) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b)
        (adjacentSite F V m i (CatLib.BMW.op₂ b M)) = letterMatrix M M' m (i, true) := by
  ext f g
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, adjacentSite_tprod, CatLib.BMW.op₂_tmul]
  simp only [map_sum, map_smul, TensorPower.insertTwo_tmul]
  have hne : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  have key : ∀ x x₁ : Fin N, (Basis.piTensorProduct fun _ : Fin m => b).repr
      (PiTensorProduct.tprod F (Function.update (Function.update (fun l => b (g l))
        ⟨i.val, by omega⟩ (b x)) ⟨i.val + 1, by omega⟩ (b x₁))) f =
      if (∀ j : Fin m, j ≠ ⟨i.val, by omega⟩ → j ≠ ⟨i.val + 1, by omega⟩ → f j = g j) ∧
        x = f ⟨i.val, by omega⟩ ∧ x₁ = f ⟨i.val + 1, by omega⟩ then 1 else 0 := by
    intro x x₁
    have h1 : Function.update (Function.update (fun l => b (g l)) ⟨i.val, by omega⟩ (b x))
        ⟨i.val + 1, by omega⟩ (b x₁) =
        fun l => b (Function.update (Function.update g ⟨i.val, by omega⟩ x)
          ⟨i.val + 1, by omega⟩ x₁ l) := by
      funext l
      by_cases hl1 : l = ⟨i.val + 1, by omega⟩
      · subst hl1
        simp
      · by_cases hl0 : l = ⟨i.val, by omega⟩
        · subst hl0
          simp
        · simp [Function.update_of_ne hl1, Function.update_of_ne hl0]
    rw [h1, ← Basis.piTensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [update_update_eq_iff g f hne]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, key,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hcond : (∀ j : Fin m, j ≠ ⟨i.val, by omega⟩ → j ≠ ⟨i.val + 1, by omega⟩ → f j = g j) ↔
      ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → f j = g j := by
    simp only [ne_eq, Fin.ext_iff]
  simp only [letterMatrix, hcond, Bool.cond_true]
  by_cases hag : ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → f j = g j
  · simp [ite_and]
  · simp [hag]

/-- The same for the letter `(i, false)`, which uses the second matrix. -/
theorem toMatrix_adjacentSite_false (m : ℕ) (i : Fin (m - 1))
    (M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) F) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b)
        (adjacentSite F V m i (CatLib.BMW.op₂ b M')) = letterMatrix M M' m (i, false) :=
  toMatrix_adjacentSite b m i M' M

omit [Module.Finite F V] in
/-- The tensor power of a diagonal operator is diagonal in the basis of pure tensors. -/
theorem piTensorProduct_map_diagonal (m : ℕ) (μ : Fin N → F) :
    (PiTensorProduct.map fun _ : Fin m => Matrix.toLin b b (Matrix.diagonal μ)) =
      Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b)
        (Matrix.diagonal fun f : Fin m → Fin N => ∏ j, μ (f j)) := by
  refine (Basis.piTensorProduct fun _ : Fin m => b).ext fun g => ?_
  rw [Matrix.toLin_self, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  have h1 : (fun j : Fin m => Matrix.toLin b b (Matrix.diagonal μ) (b (g j))) =
      fun j => μ (g j) • b (g j) := by
    funext j
    rw [Matrix.toLin_self]
    simp [Matrix.diagonal_apply]
  rw [h1, MultilinearMap.map_smul_univ]
  simp [Matrix.diagonal_apply, Basis.piTensorProduct_apply]

omit [Module.Finite F V] in
/-- The trace of a product of an operator with a diagonal operator, as a state sum. -/
theorem trace_toLin_comp_diagonal (m : ℕ) (W : Matrix (Fin m → Fin N) (Fin m → Fin N) F)
    (D : (Fin m → Fin N) → F) :
    LinearMap.trace F (⨂[F]^m V)
        (Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => b)
            (Basis.piTensorProduct fun _ : Fin m => b) W ∘ₗ
          Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => b)
            (Basis.piTensorProduct fun _ : Fin m => b) (Matrix.diagonal D)) =
      ∑ f, W f f * D f := by
  rw [← Matrix.toLin_mul, LinearMap.trace_eq_matrix_trace F
    (Basis.piTensorProduct fun _ : Fin m => b), LinearMap.toMatrix_toLin, Matrix.trace]
  simp [Matrix.mul_diagonal]

end CatLib.YangBaxter

namespace CatLib.YangBaxter

namespace EnhancedYangBaxterOperator

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (E : EnhancedYangBaxterOperator V) (b : Module.Basis (Fin N) ℂ V)

/-- The operator of the braid of a word, for an enhanced Yang–Baxter operator whose `R`-matrix
and its inverse have the matrices `M` and `M'`, has the matrix of the word. -/
theorem braidRep_mk (M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hM : E.R.toLinearMap = CatLib.BMW.op₂ b M) (hM' : E.R.symm.toLinearMap = CatLib.BMW.op₂ b M') (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    ((E.braidRep m (CatLib.ArtinBraid.GroupOn.mk m (FreeGroup.mk w)) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^m V)) : Module.End ℂ (⨂[ℂ]^m V)) =
      Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => b)
        (Basis.piTensorProduct fun _ : Fin m => b) (wordMatrix M M' m w) := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one, wordMatrix_nil, Matrix.toLin_one]
    rfl
  | cons x w ih =>
    have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [hx, map_mul, map_mul, Units.val_mul, ih, wordMatrix_cons, Matrix.toLin_mul
      (Basis.piTensorProduct fun _ : Fin m => b) (Basis.piTensorProduct fun _ : Fin m => b)
      (Basis.piTensorProduct fun _ : Fin m => b), Module.End.mul_eq_comp]
    congr 1
    obtain ⟨i, s⟩ := x
    cases s
    · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h1, map_inv, CatLib.ArtinBraid.GroupOn.mk_of, braidRep_σ_inv, hM',
        ← toMatrix_adjacentSite_false b m i M M', Matrix.toLin_toMatrix]
    · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [h1, CatLib.ArtinBraid.GroupOn.mk_of, braidRep_σ, hM, ← toMatrix_adjacentSite b m i M M',
        Matrix.toLin_toMatrix]

end EnhancedYangBaxterOperator

end CatLib.YangBaxter

/-!
# State sums of braid words on few strands

The state sum `∑_f (wordMatrix R R' m w) f f * ∏_j c (f j)` of a braid word, for a diagonal
operator with entries `c`, is evaluated for the empty word and for words on two strands.  The
operators `R` and `R'` are arbitrary matrices.
-/

namespace CatLib.YangBaxter

variable {k : Type*} [CommSemiring k] {N : ℕ}

/-- The state sum of the empty word on `m` strands is the `m`-th power of the sum of the
diagonal entries. -/
theorem stateSum_nil (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (m : ℕ) (c : Fin N → k) :
    ∑ f : Fin m → Fin N, wordMatrix R R' m [] f f * ∏ j, c (f j) = (∑ a, c a) ^ m := by
  simp only [wordMatrix_nil, Matrix.one_apply_eq, one_mul]
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin N)))
    (fun (_ : Fin m) (a : Fin N) => c a)
  simp only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- The state sum of a word on two strands is the sum of the diagonal entries of the product of
the matrices of its letters, weighted by the diagonal operator on both factors. -/
theorem stateSum_two (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (w : List (Fin (2 - 1) × Bool)) (c : Fin N → k) :
    ∑ f : Fin 2 → Fin N, wordMatrix R R' 2 w f f * ∏ j, c (f j) =
      ∑ a, ∑ b, ((w.map fun x => bif x.2 then R else R').prod) (a, b) (a, b) * (c a * c b) := by
  rw [wordMatrix_two, ← Finset.sum_product', Finset.univ_product_univ,
    ← (piFinTwoEquiv fun _ => Fin N).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Fin.prod_univ_two]

end CatLib.YangBaxter
