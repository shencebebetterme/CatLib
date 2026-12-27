/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.MatrixInertia
public import CatLib.NumberTheory.MatrixGaussSum
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Stable congruence invariance of linking Gauss sums

We work with integral matrices throughout. This is the algebraic part of
the Murakami–Ohtsuki–Okada construction for surgery presentations.
-/

@[expose] public section
open scoped Matrix
open Matrix

namespace CatLib.ModularFunctor

variable {k : Type*} [Field k] {N : ℕ} [NeZero N] {q : k}
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
private theorem zpow_sum_eq_prod (hq : q ≠ 0) (f : ι → ℤ) (s : Finset ι) :
    q ^ (∑ i ∈ s, f i) = ∏ i ∈ s, q ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hq, ih]

omit [DecidableEq ι] in
private theorem sum_eq_diag_add_upper [LinearOrder ι] (f : ι → ι → ℤ)
    (h : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, (f i i + ∑ j ∈ Finset.univ.filter (i < ·), 2 * f i j) := by
  let u (i j : ι) := if i < j then f i j else 0
  have H (i j : ι) : f i j = (if i = j then f i i else 0) + (u i j + u j i) := by
    rcases lt_trichotomy i j with h' | rfl | h'
    · simp [u, h', h'.ne, h'.not_gt]
    · simp [u]
    · simp [u, h', h'.ne', h'.not_gt, h i j]
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i i else 0) + (u i j + u j i)) :=
      Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ (H i)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm (f := fun i j => u j i), ← two_mul]
      simp only [u, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]

/-- For a symmetric matrix the diagonal terms are powers of quadratic twists.
The off-diagonal entries occur in pairs, each giving one power of the polarization. -/
theorem quadraticGaussSum_eq_diagonal_upper {ι : Type*} [Fintype ι] [LinearOrder ι] (hq : q ≠ 0)
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    quadraticGaussSum N q A = ∑ x : ι → ZMod N, ∏ i,
      (q ^ ((x i).val : ℤ) ^ 2) ^ A i i *
      ∏ j ∈ Finset.univ.filter (i < ·),
        (q ^ (2 * (((x i).val : ℤ) * (x j).val))) ^ A i j := by
  refine Fintype.sum_congr _ _ fun x => ?_
  let v (i : ι) := ((x i).val : ℤ)
  let f i j := v i * (A i j * v j)
  have h i j : f i j = f j i := by
    dsimp only [f]
    rw [show A i j = A j i from congrFun (congrFun hA.eq j) i]
    ring
  change q ^ (v ⬝ᵥ A *ᵥ v) = _
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [sum_eq_diag_add_upper f h, zpow_sum_eq_prod hq]
  refine Fintype.prod_congr _ _ fun i => ?_
  rw [zpow_add₀ hq, zpow_sum_eq_prod hq]
  congr 1
  · rw [← _root_.zpow_mul]
    congr 1
    dsimp only [f, v]
    ring
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← _root_.zpow_mul]
    congr 1
    dsimp only [f, v]
    ring

/-- The Murakami–Ohtsuki–Okada sum divided by one positive or negative
Gauss factor per positive or negative eigenvalue. The zero eigenvalues
contribute no denominator. -/
noncomputable def linkingGaussSum (N : ℕ) [NeZero N] (q : k) (A : Matrix ι ι ℤ) : k :=
  quadraticGaussSum N q A /
    (quadraticGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ^ (A.map (Int.cast : ℤ → ℝ)).posInertia *
      quadraticGaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia)

/-- A zero matrix contributes one free colour per component. -/
theorem linkingGaussSum_zero :
    linkingGaussSum N q (0 : Matrix ι ι ℤ) = (N : k) ^ Fintype.card ι := by
  have hp : (0 : Matrix ι ι ℝ).posInertia = 0 := by
    rw [← diagonal_zero, posInertia_diagonal]
    simp
  have hn : (0 : Matrix ι ι ℝ).negInertia = 0 := by
    rw [negInertia_eq_posInertia_neg, neg_zero, hp]
  rw [linkingGaussSum, Matrix.map_zero _ Int.cast_zero, hp, hn]
  simp [quadraticGaussSum, ZMod.card]

/-- The empty presentation has value one. -/
theorem linkingGaussSum_empty [IsEmpty ι] (A : Matrix ι ι ℤ) :
    linkingGaussSum N q A = 1 := by
  rw [Subsingleton.elim A 0, linkingGaussSum_zero, Fintype.card_eq_zero, pow_zero]

/-- The normalised Gauss sum does not change under a unimodular congruence and relabelling. -/
theorem linkingGaussSum_eq_of_congr (h₂ : q ^ (2 * N) = 1) (hN : q ^ (N * N) = 1) (e : ι ≃ κ)
    {A M : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (hA : A.IsSymm) (hM : IsUnit M.det)
    (hB : B.submatrix e e = M * A * Mᵀ) :
    linkingGaussSum N q B = linkingGaussSum N q A := by
  simp only [linkingGaussSum, quadraticGaussSum]
  rw [← sum_zpow_dotProduct_submatrix e B, hB, sum_zpow_dotProduct_mul_mul_transpose h₂ hN hA hM,
    ← posInertia_map_intCast_mul_mul_transpose hA M hM.ne_zero,
    ← negInertia_map_intCast_mul_mul_transpose hA M hM.ne_zero, ← hB,
    posInertia_map_intCast_eq_of_equiv e (B.submatrix e e) B fun _ _ => rfl,
    negInertia_map_intCast_eq_of_equiv e (B.submatrix e e) B fun _ _ => rfl]

/-- Simultaneously reversing the selected component orientations negates
the corresponding rows and columns of the linking matrix. -/
theorem linkingGaussSum_reorient (h₂ : q ^ (2 * N) = 1) (hN : q ^ (N * N) = 1)
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) (ε : ι → ℤˣ) :
    linkingGaussSum N q (Matrix.of fun i j => (ε i : ℤ) * A i j * (ε j : ℤ)) =
      linkingGaussSum N q A := by
  apply linkingGaussSum_eq_of_congr h₂ hN (Equiv.refl ι) hA
    (M := diagonal fun i => (ε i : ℤ))
  · rw [det_diagonal]
    exact ⟨∏ i, ε i, map_prod (Units.coeHom ℤ) ε Finset.univ⟩
  · ext i j
    simp only [submatrix_apply, Equiv.refl_apply, Matrix.of_apply, diagonal_transpose,
      mul_diagonal, diagonal_mul]

/-- A handle slide at matrix level adds a multiple of one row to another
and performs the same operation on the columns. -/
theorem linkingGaussSum_slide (h₂ : q ^ (2 * N) = 1) (hN : q ^ (N * N) = 1)
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) {i j : ι} (h : i ≠ j) (c : ℤ) :
    linkingGaussSum N q (transvection i j c * A * (transvection i j c)ᵀ) =
      linkingGaussSum N q A :=
  linkingGaussSum_eq_of_congr h₂ hN (Equiv.refl ι) hA (M := transvection i j c)
    (by rw [det_transvection_of_ne i j h]; exact isUnit_one) rfl

/-- The normalised Gauss sum is multiplicative on block sums. -/
theorem linkingGaussSum_fromBlocks (hq : q ≠ 0) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    linkingGaussSum N q (fromBlocks A 0 0 B) =
      linkingGaussSum N q A * linkingGaussSum N q B := by
  simp only [linkingGaussSum, quadraticGaussSum]
  rw [sum_zpow_dotProduct_fromBlocks hq, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_zero _ Int.cast_zero, posInertia_fromBlocks_zero, negInertia_fromBlocks_zero,
    pow_add, pow_add, div_mul_div_comm, mul_mul_mul_comm]

/-- The normalised Gauss sum of a diagonal matrix with entries `±1` is `1`. -/
theorem linkingGaussSum_diagonal (hq : q ≠ 0)
    (hp : quadraticGaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    (hn : quadraticGaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    {d : ι → ℤ} (hd : ∀ i, IsUnit (d i)) : linkingGaussSum N q (diagonal d) = 1 := by
  rw [quadraticGaussSum_one_eq] at hp
  rw [quadraticGaussSum_neg_one_eq] at hn
  have hG : quadraticGaussSum N q (diagonal d) =
      ∏ i, ∑ y : ZMod N, q ^ (d i * (y.val : ℤ) ^ 2) := by
    rw [quadraticGaussSum, Fintype.prod_sum]
    refine Fintype.sum_congr _ _ fun x => ?_
    simp only [dotProduct, mulVec_diagonal]
    let f : ι → ℤ := fun i => ((x i).val : ℤ) * (d i * ((x i).val : ℤ))
    rw [show (∑ i, ((x i).val : ℤ) * (d i * ((x i).val : ℤ))) = ∑ i, f i from rfl]
    rw [zpow_sum_eq_prod hq]
    refine Finset.prod_congr rfl fun i _ => congrArg (q ^ ·) ?_
    ring
  rw [linkingGaussSum, quadraticGaussSum_one_eq, quadraticGaussSum_neg_one_eq, hG,
    diagonal_map Int.cast_zero, posInertia_diagonal, negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  have hterm : ∀ i, (∑ y : ZMod N, q ^ (d i * (y.val : ℤ) ^ 2)) =
      (∑ y : ZMod N, q ^ (1 * (y.val : ℤ) ^ 2)) ^ (if 0 < ((d i : ℤ) : ℝ) then 1 else 0) *
        (∑ y : ZMod N, q ^ (-1 * (y.val : ℤ) ^ 2)) ^ (if ((d i : ℤ) : ℝ) < 0 then 1 else 0) :=
    fun i => by rcases Int.isUnit_iff.1 (hd i) with h | h <;> simp [h]
  rw [Fintype.prod_congr _ _ hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id,
    div_self]
  exact mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hn)

/-- Stabilization and integral congruence together. An arbitrary number
of split positive and negative unit summands may be added on either side.
No nonsingularity assumption on either original linking form is needed. -/
theorem linkingGaussSum_eq_of_stable_congr [CharZero k]
    (hq : (N % 4 ≠ 2 ∧ IsPrimitiveRoot q N) ∨ (Even N ∧ IsPrimitiveRoot q (2 * N)))
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (hA : A.IsSymm)
    {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {d : σ → ℤ} {d' : τ → ℤ} (hd : ∀ i, IsUnit (d i)) (hd' : ∀ i, IsUnit (d' i))
    (e : ι ⊕ σ ≃ κ ⊕ τ) (M : Matrix (ι ⊕ σ) (ι ⊕ σ) ℤ) (hM : IsUnit M.det)
    (h : (fromBlocks B 0 0 (diagonal d')).submatrix e e =
      M * fromBlocks A 0 0 (diagonal d) * Mᵀ) :
    linkingGaussSum N q A = linkingGaussSum N q B := by
  obtain ⟨h₂, hN⟩ := quadraticGaussSum_periods hq
  obtain ⟨hp, hn⟩ := quadraticGaussSum_ne_zero_of_admissible hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (NeZero.ne N) (NeZero.ne N))] at hN
    exact zero_ne_one hN
  have ha : (fromBlocks A 0 0 (diagonal d)).IsSymm := by
    rw [IsSymm, fromBlocks_transpose, hA.eq, transpose_zero, transpose_zero, diagonal_transpose]
  have he := linkingGaussSum_eq_of_congr h₂ hN e ha hM h
  rwa [linkingGaussSum_fromBlocks hq0, linkingGaussSum_fromBlocks hq0,
    linkingGaussSum_diagonal hq0 hp hn hd, linkingGaussSum_diagonal hq0 hp hn hd',
    mul_one, mul_one, eq_comm] at he

end CatLib.ModularFunctor
