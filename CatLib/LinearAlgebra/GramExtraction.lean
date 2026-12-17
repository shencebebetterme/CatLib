/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:15:55 +08:00
-/
module

public import CatLib.LinearAlgebra.GramColumns
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Recovering selected columns from an integral Gram matrix

Suppose `G = F * Fᵀ`. A row of `R` specifies an integral combination of
the rows of the unknown factor `F`. When its squared norm is `d²` and
all its coordinates are divisible by `d ≠ 0`, division gives a signed
coordinate vector. Pairwise orthogonality makes the selected coordinates
distinct. Pairing with the original rows recovers the corresponding
columns, even if the selected combinations do not span.

The divisibility assumption concerns `R * F` itself. It cannot in general
be checked on `R * G` instead. The row vectors `[2]` and `[1,1,1,1]` have
the same Gram matrix, but only the first is divisible by two.
-/

@[expose] public section
namespace CatLib.IntegralGram
open Matrix

variable {ι κ ν : Type*} [Fintype ν]

/-- An integral vector of squared norm `d * d` divisible by `d ≠ 0` lies
on a coordinate axis. We state the result by evaluating its dot product
against an arbitrary row `b`. -/
theorem signed_axis (x : ν → ℤ) (d : ℤ) (nz : d ≠ 0)
    (norm : x ⬝ᵥ x = d * d) (div : ∀ j, d ∣ x j) :
    ∃ (j : ν) (s : ℤ), (s = 1 ∨ s = -1) ∧ ∀ b : ν → ℤ, b ⬝ᵥ x = b j * s * d := by
  classical
  choose y hy using div
  have unit : ∑ j, y j * y j = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero nz nz)
    rw [mul_one, Finset.mul_sum]
    refine Eq.trans ?_ norm
    exact Finset.sum_congr rfl fun j _ => by rw [hy, mul_mul_mul_comm]
  obtain ⟨j, hj, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (unit.trans_ne one_ne_zero)
  have pos : 0 < y j * y j := lt_of_le_of_ne (mul_self_nonneg _) ne.symm
  rw [← Finset.add_sum_erase _ _ hj] at unit
  have nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j, y i * y i :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨j, y j, mul_self_eq_one_iff.mp (by omega), fun b => ?_⟩
  unfold dotProduct
  rw [Finset.sum_eq_single_of_mem j hj, hy, mul_comm d, mul_assoc]
  intro i _ hi
  have le := Finset.single_le_sum (f := fun k => y k * y k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  have zero : y i = 0 := eq_zero_of_mul_self_eq_zero
    (by have := mul_self_nonneg (y i); omega)
  rw [hy, zero, mul_zero, mul_zero]

variable [Fintype ι] [DecidableEq κ]

/-- A family of mutually orthogonal row combinations of squared lengths
`d a * d a` selects distinct columns of `F`. Up to one sign per column
their entries are the Gram pairings `(G * Rᵀ) i a` divided by `d a`. -/
theorem extract_signed (F : Matrix ι ν ℤ) (G : Matrix ι ι ℤ) (R : Matrix κ ι ℤ)
    (d : κ → ℤ) (gram : F * Fᵀ = G) (orth : R * G * Rᵀ = diagonal fun a => d a * d a)
    (nz : ∀ a, d a ≠ 0) (div : ∀ a j, d a ∣ (R * F) a j) :
    ∃ (e : κ ↪ ν) (s : κ → ℤ), (∀ a, s a = 1 ∨ s a = -1) ∧
      ∀ i a, (G * Rᵀ) i a = F i (e a) * s a * d a := by
  let X := R * F
  have hX : X * Xᵀ = diagonal fun a => d a * d a := by
    rw [← orth, ← gram]
    simp only [X, transpose_mul, Matrix.mul_assoc]
  have norm (a : κ) : X a ⬝ᵥ X a = d a * d a := by
    change (X * Xᵀ) a a = _
    rw [hX, diagonal_apply_eq]
  choose f s sign pair using fun a => signed_axis (X a) (d a) (nz a) (norm a) (div a)
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    have h : X a ⬝ᵥ X b = 0 := by
      change (X * Xᵀ) a b = 0
      rw [hX, diagonal_apply_ne _ ne]
    rw [pair, ← eq] at h
    have ns : s b ≠ 0 := by rcases sign b with t|t <;> simp [t]
    have zero := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (nz b))).resolve_right ns
    have t := norm a
    rw [pair, zero, zero_mul, zero_mul] at t
    exact mul_ne_zero (nz a) (nz a) t.symm
  refine ⟨⟨f, inj⟩, s, sign, fun i a => ?_⟩
  rw [← gram, Matrix.mul_assoc, ← transpose_mul]
  exact pair a (F i)

variable [Fintype κ]

/-- Recover prescribed nonnegative columns `H` from their pairings with
the rows of `F`. The equations `R * H = diagonal d` and
`G * Rᵀ = H * diagonal d` use only the proposed columns and Gram data.
No bound on the number of remaining columns is required. -/
theorem extract (F : Matrix ι ν ℤ) (H : Matrix ι κ ℤ) (G : Matrix ι ι ℤ)
    (R : Matrix κ ι ℤ) (d : κ → ℤ) (gram : F * Fᵀ = G)
    (left : R * H = diagonal d) (pair : G * Rᵀ = H * diagonal d)
    (nz : ∀ a, d a ≠ 0) (div : ∀ a j, d a ∣ (R * F) a j)
    (posF : ∀ i j, 0 ≤ F i j) (posH : ∀ i a, 0 ≤ H i a) :
    ∃ e : κ ↪ ν, ∀ i a, F i (e a) = H i a := by
  have orth : R * G * Rᵀ = diagonal fun a => d a * d a := by
    rw [Matrix.mul_assoc, pair, ← Matrix.mul_assoc, left, diagonal_mul_diagonal]
  obtain ⟨e, s, sign, eq⟩ := extract_signed F G R d gram orth nz div
  refine ⟨e, fun i a => ?_⟩
  have h := eq i a
  rw [pair, mul_diagonal] at h
  have hs := mul_right_cancel₀ (nz a) h
  rcases sign a with t|t
  · simpa [t] using hs.symm
  rw [t, mul_neg_one] at hs
  have hf := posF i (e a)
  have hh := posH i a
  omega

/-- If `R * G * Rᵀ = 1` and `G * Rᵀ` is nonnegative, its columns occur
in every nonnegative integral Gram factor of `G`, with multiplicity. -/
theorem extract_orthonormal (F : Matrix ι ν ℤ) (G : Matrix ι ι ℤ) (R : Matrix κ ι ℤ)
    (gram : F * Fᵀ = G) (orth : R * G * Rᵀ = 1)
    (posF : ∀ i j, 0 ≤ F i j) (pos : ∀ i a, 0 ≤ (G * Rᵀ) i a) :
    ∃ e : κ ↪ ν, ∀ i a, F i (e a) = (G * Rᵀ) i a := by
  apply extract F (G * Rᵀ) G R (fun _ => 1) gram _ _ (fun _ => one_ne_zero)
    (fun _ _ => one_dvd _) posF pos
  · rw [← Matrix.mul_assoc, orth, diagonal_one]
  · rw [diagonal_one, Matrix.mul_one]

omit [Fintype ι] [DecidableEq κ] in
open scoped Classical in
/-- After matching the columns of `H` to distinct columns of `F`, restrict
`F` to the complementary columns. Their Gram is the residual
`F * Fᵀ - H * Hᵀ`. This identity also applies to submatrices obtained by
other methods of column recognition. -/
theorem residual (F : Matrix ι ν ℤ) (H : Matrix ι κ ℤ) (e : κ ↪ ν)
    (match_col : ∀ i a, F i (e a) = H i a) :
    let C := F.submatrix id (fun j : {j // j ∉ Set.range e} => j.val)
    C * Cᵀ = F * Fᵀ - H * Hᵀ := by
  intro C
  rw [eq_sub_iff_add_eq, add_comm]
  ext i j
  have s := Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ Set.range e)
    (fun x => F i x * F j x)
  refine Eq.trans ?_ s
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  apply congrArg₂ (· + ·) _ rfl
  refine @Fintype.sum_equiv κ {x // x ∈ Set.range e} ℤ _ (Subtype.fintype _) _
    (Equiv.ofInjective e e.injective) _ _ fun a => ?_
  change H i a * H j a = F i (e a) * F j (e a)
  rw [match_col, match_col]

omit [DecidableEq κ] in
/-- Extend a prescribed matching `e` of the columns of `H` to a numbering
of all columns of `F`. Only the residual Gram needs a split factor `K`
with integral left inverse `S`. In particular the original Gram need
not admit any split factor. -/
theorem complete_of_residual {τ : Type*} [Fintype τ] [DecidableEq τ]
    (F : Matrix ι ν ℤ) (H : Matrix ι κ ℤ) (e : κ ↪ ν) (K : Matrix ι τ ℤ)
    (S : Matrix τ ι ℤ) (match_col : ∀ i a, F i (e a) = H i a)
    (gram : F * Fᵀ - H * Hᵀ = K * Kᵀ) (left : S * K = 1)
    (dom : ∀ j, j ∉ Set.range e → ∃ i, F i j ≠ 0)
    (posF : ∀ i j, j ∉ Set.range e → 0 ≤ F i j) (posK : ∀ i b, 0 ≤ K i b) :
    ∃ p : κ ⊕ τ ≃ ν, (∀ a, p (.inl a) = e a) ∧ ∀ i b, F i (p (.inr b)) = K i b := by
  classical
  let C := F.submatrix id (fun j : {j // j ∉ Set.range e} => j.val)
  have gr : C * Cᵀ = K * Kᵀ := (residual F H e match_col).trans gram
  obtain ⟨u, hu⟩ := equiv C K S gr left (fun j => dom j.val j.property)
    (fun i j => posF i j.val j.property) posK
  let p := (Equiv.sumCongr (Equiv.ofInjective e e.injective) u).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range e))
  exact ⟨p, fun _ => rfl, hu⟩

/-- A left inverse with row denominators `d a` still gives full rigidity
when the corresponding combinations of rows of `F` are divisible by
those denominators. Specializing to `d a = 1` recovers `IntegralGram.equiv`. -/
theorem equiv_of_divisible (F : Matrix ι ν ℤ) (H : Matrix ι κ ℤ) (R : Matrix κ ι ℤ)
    (d : κ → ℤ) (gram : F * Fᵀ = H * Hᵀ) (left : R * H = diagonal d)
    (nz : ∀ a, d a ≠ 0) (div : ∀ a j, d a ∣ (R * F) a j)
    (dom : ∀ j, ∃ i, F i j ≠ 0)
    (posF : ∀ i j, 0 ≤ F i j) (posH : ∀ i a, 0 ≤ H i a) :
    ∃ e : κ ≃ ν, ∀ i a, F i (e a) = H i a := by
  classical
  have pair : H * Hᵀ * Rᵀ = H * diagonal d := by
    rw [Matrix.mul_assoc, ← transpose_mul, left, diagonal_transpose]
  obtain ⟨e, eq⟩ := extract F H _ R d gram left pair nz div posF posH
  have onto : Function.Surjective e := by
    intro j
    by_contra outside
    obtain ⟨i, ne⟩ := dom j
    let C := F.submatrix id (fun k : {k // k ∉ Set.range e} => k.val)
    have zero : C * Cᵀ = 0 := by rw [show C * Cᵀ = _ from residual F H e eq, gram, sub_self]
    have row : C i ⬝ᵥ C i = 0 := congrArg (fun m => m i i) zero
    exact ne (congrFun (dotProduct_self_eq_zero.mp row) ⟨j, outside⟩)
  exact ⟨Equiv.ofBijective e ⟨e.injective, onto⟩, eq⟩

/-- If deleting a unit column leaves the Gram of a split integral factor
`H`, then the original width is `Fintype.card K + 1`, where `K` indexes
the columns of `H`. No sign hypothesis is necessary. -/
theorem card_of_unit_column {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq K] (F : Matrix I J ℤ) (H : Matrix I K ℤ)
    (R : Matrix K I ℤ) (r : I) (j : J) (unit : IsUnitColumn F r j)
    (gram : ∀ i k, (F * Fᵀ) i k =
      (if i = r then 1 else 0) * (if k = r then 1 else 0) + (H * Hᵀ) i k)
    (left : R * H = 1) (dom : ∀ j, ∃ i, F i j ≠ 0) :
    Fintype.card J = Fintype.card K + 1 := by
  classical
  let G : Matrix I {l // l ≠ j} ℤ := Matrix.of fun i l => F i l.val
  have eq : G * Gᵀ = H * Hᵀ := by
    ext i k
    have h := gram i k
    rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ j, Matrix.transpose_apply,
      unit i, unit k] at h
    exact add_left_cancel h
  have c := card G H R eq left (fun l => dom l.val)
  have d : Fintype.card {l : J // l ≠ j} = Fintype.card J - 1 := by
    simp
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro j)
  omega

end CatLib.IntegralGram
