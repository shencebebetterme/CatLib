/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, LawrenceKrammer/Matrix, LawrenceKrammer/Relations, LawrenceKrammer/Basic, LawrenceKrammer/Rep.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Basic
public import CatLib.BraidGroup.LawrenceKrammer.Action
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import CatLib.BraidGroup.Words

@[expose] public section

/-!
# The matrices of the Lawrence–Krammer representation

Bigelow's Theorem 4.1 describes the Lawrence–Krammer representation of the braid group on `n`
strands on a free module with basis `v_{j,k}`, `1 ≤ j < k ≤ n`, by an explicit formula for the
image of each basis vector under each Artin generator. This file records that formula, over an
arbitrary commutative ring `R` with two parameters `q` and `t`.

All indices are numbered from `0`, as are the Artin generators in `CatLib.CatLib.ArtinBraid.Basic`: the basis
vectors are indexed by the pairs `(j, k)` with `j < k < n`, and the generator with index `i`
exchanges the positions `i` and `i + 1`. The six cases of the formula are invariant under a
common shift of `i`, `j` and `k`, so they read as in the source.

## Main definitions

* `LawrenceKrammer.coeff q t i j k a b`: the coefficient of the basis vector `v_{a,b}` in the
  image of `v_{j,k}` under the generator with index `i`.
* `LawrenceKrammer.genMatrix q t n i`: the matrix of the generator with index `i` on the basis
  of pairs `(j, k)`, `j < k < n`.
-/

namespace CatLib.LawrenceKrammer

variable {R : Type*} [CommRing R]

/-- The coefficient of the basis vector `v_{a,b}` in the image of the basis vector `v_{j,k}`
(for `j < k`) under the Artin generator with index `i`. The six cases are those of the formula
of Theorem 4.1, in the order: `i = j - 1`; `i = j ≠ k - 1`; `i = k - 1 ≠ j`; `i = k`;
`i = j = k - 1`; and `i ∉ {j - 1, j, k - 1, k}`, where the vector is fixed. In each case the
image is a combination of at most three basis vectors, and the coefficient is the sum of the
contributions of those equal to `v_{a,b}`. -/
def coeff (q t : R) (i j k a b : ℕ) : R :=
  if i + 1 = j then
    (if (i, k) = (a, b) then q else 0) + (if (i, j) = (a, b) then q ^ 2 - q else 0) +
      (if (j, k) = (a, b) then 1 - q else 0)
  else if i = j ∧ i + 1 ≠ k then
    if (j + 1, k) = (a, b) then 1 else 0
  else if i + 1 = k ∧ i ≠ j then
    (if (j, i) = (a, b) then q else 0) + (if (j, k) = (a, b) then 1 - q else 0) -
      (if (i, k) = (a, b) then (q ^ 2 - q) * t else 0)
  else if i = k then
    if (j, k + 1) = (a, b) then 1 else 0
  else if i = j ∧ i + 1 = k then
    if (j, k) = (a, b) then -(t * q ^ 2) else 0
  else
    if (j, k) = (a, b) then 1 else 0

/-- The matrix of the Artin generator with index `i` in the Lawrence–Krammer representation of
the braid group on `n` strands, with parameters `q` and `t` in a commutative ring: rows and
columns are indexed by the pairs `(j, k)` with `j < k < n`, and the column of `(j, k)` holds the
coefficients of the image of the basis vector `v_{j,k}`, namely

* `v_{j,k}` if `i ∉ {j - 1, j, k - 1, k}`;
* `q v_{i,k} + (q² - q) v_{i,j} + (1 - q) v_{j,k}` if `i = j - 1`;
* `v_{j+1,k}` if `i = j ≠ k - 1`;
* `q v_{j,i} + (1 - q) v_{j,k} - (q² - q) t v_{i,k}` if `i = k - 1 ≠ j`;
* `v_{j,k+1}` if `i = k`;
* `-t q² v_{j,k}` if `i = j = k - 1`.

See more: bigelow-braid-groups-linear p.10
Convention: indices from 0 (`i` is the source's σ_{i+1}, `(j, k)` its v_{j+1,k+1}); column `(j, k)` is the image of v_{j,k}; the case `i = k - 1 ≠ j` ends in minus (q² - q) t v_{i,k}: with the printed plus, σ₁σ₂σ₁ v_{1,3} and σ₂σ₁σ₂ v_{1,3} differ (v_{1,2}-coefficients -tq²(q² - q) and tq²(q² - q)). -/
def genMatrix (q t : R) (n : ℕ) (i : Fin (n - 1)) :
    Matrix {p : Fin n × Fin n // p.1 < p.2} {p : Fin n × Fin n // p.1 < p.2} R :=
  Matrix.of fun a b => coeff q t i b.1.1 b.1.2 a.1.1 a.1.2

end CatLib.LawrenceKrammer

/-!
# The relations between the Lawrence–Krammer matrices

The matrices `LawrenceKrammer.genMatrix q t n i` are the restrictions of the endomorphisms
`LawrenceKrammer.act q t i` of `CatLib.BraidGroup.LawrenceKrammer.Action` to the span of the basis
vectors `(j, k)` with `j < k < n` (`act_emb`): their entries are the coefficients of the columns
`LawrenceKrammer.column` (`genMatrix_apply`). Hence, for all `n`, the braid relations, the cubic
relation and the invertibility of the matrices, the value `q^(2n) t²` of the full twist
`(σ_{n-1} ⋯ σ_1)^n`, and the compatibility of the matrices with ring homomorphisms.
-/

namespace CatLib.LawrenceKrammer

open Finsupp

variable {R : Type*} [CommRing R] (q t : R)

/-- The values of `column` are the coefficients `coeff`. -/
theorem column_apply (i j k a b : ℕ) : column q t i j k (a, b) = coeff q t i j k a b := by
  unfold column coeff
  split_ifs <;> simp [*]

open scoped Matrix

/-- The entries of the matrix of a generator are the coefficients of the columns `column`. -/
theorem genMatrix_apply (n : ℕ) (i : Fin (n - 1)) (a b : Pair n) :
    genMatrix q t n i a b = column q t i b.1.1 b.1.2 ((a.1.1 : ℕ), (a.1.2 : ℕ)) :=
  (column_apply q t i _ _ _ _).symm

/-- The matrix of a generator is the restriction of the corresponding endomorphism of the free
module on `ℕ × ℕ`. -/
theorem act_emb (n : ℕ) (i : Fin (n - 1)) (c : Pair n → R) :
    act q t i (emb n c) = emb n (genMatrix q t n i *ᵥ c) :=
  act_emb_of_column (by have := i.isLt; omega) (genMatrix_apply q t n i) c

/-- The matrices of generators that are not neighbours commute. -/
theorem genMatrix_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    genMatrix q t n i * genMatrix q t n j = genMatrix q t n j * genMatrix q t n i :=
  mul_comm_of_column (by have := j.isLt; omega) h (genMatrix_apply q t n i)
    (genMatrix_apply q t n j)

/-- The matrices of neighbouring generators satisfy the braid relation. -/
theorem genMatrix_braid {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    genMatrix q t n i * genMatrix q t n j * genMatrix q t n i =
      genMatrix q t n j * genMatrix q t n i * genMatrix q t n j :=
  braid_of_column (by have := j.isLt; omega) (genMatrix_apply q t n i)
    (by rw [h]; exact genMatrix_apply q t n j)

/-- The cubic relation `(σ - 1)(σ + q)(σ + t q²) = 0` for the matrix of a generator, in
expanded form. -/
theorem genMatrix_cubic {n : ℕ} (i : Fin (n - 1)) :
    genMatrix q t n i * genMatrix q t n i * genMatrix q t n i +
        (q + t * q ^ 2 - 1) • (genMatrix q t n i * genMatrix q t n i) +
        (t * q ^ 3 - q - t * q ^ 2) • genMatrix q t n i = (t * q ^ 3) • 1 :=
  cubic_of_column (by have := i.isLt; omega) (genMatrix_apply q t n i)

/-- The full twist: the `n`-th power of the product `σ_{n-1} ⋯ σ_1` of the matrices of the
generators, in decreasing order, is the scalar matrix `q^(2n) t²`. -/
theorem genMatrix_fullTwist (n : ℕ) :
    (List.ofFn (genMatrix q t n)).reverse.prod ^ n =
      (q ^ (2 * n) * t ^ 2) • (1 : Matrix (Pair n) (Pair n) R) :=
  fullTwist_of_column (genMatrix_apply q t n)

/-- The matrix `σ² + (q + t q² - 1) σ + (t q³ - q - t q²)`, which is `t q³` times the inverse of
the matrix `σ` of a generator. -/
noncomputable def genAdjoint (n : ℕ) (i : Fin (n - 1)) : Matrix (Pair n) (Pair n) R :=
  genMatrix q t n i * genMatrix q t n i + (q + t * q ^ 2 - 1) • genMatrix q t n i +
    (t * q ^ 3 - q - t * q ^ 2) • 1

theorem genMatrix_mul_genAdjoint {n : ℕ} (i : Fin (n - 1)) :
    genMatrix q t n i * genAdjoint q t n i = (t * q ^ 3) • 1 := by
  rw [← genMatrix_cubic q t i, genAdjoint]
  simp only [mul_add, Matrix.mul_smul, Matrix.mul_one, mul_assoc]

theorem genAdjoint_mul_genMatrix {n : ℕ} (i : Fin (n - 1)) :
    genAdjoint q t n i * genMatrix q t n i = (t * q ^ 3) • 1 := by
  rw [← genMatrix_cubic q t i, genAdjoint]
  simp only [add_mul, Matrix.smul_mul, Matrix.one_mul, mul_assoc]

/-- The matrices of the generators are compatible with ring homomorphisms. -/
theorem genMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (i : Fin (n - 1)) :
    (genMatrix q t n i).map f = genMatrix (f q) (f t) n i := by
  ext a b
  simp only [Matrix.map_apply, genMatrix, Matrix.of_apply, coeff]
  split_ifs <;> simp

end CatLib.LawrenceKrammer

/-!
# The Lawrence–Krammer representation in matrix form

For a commutative ring `R` and two units `q`, `t` of `R`, the matrices
`LawrenceKrammer.genMatrix q t n i` of Bigelow's Theorem 4.1 are invertible and satisfy Artin's
braid relations (`CatLib.BraidGroup.LawrenceKrammer.Basic`). They therefore define a
representation of the braid group on `n` strands by invertible matrices of size `n (n - 1) / 2`,
the Lawrence–Krammer representation.

## Main definitions

* `LawrenceKrammer.genUnit q t n i`: the matrix of the generator `σ i` as an invertible matrix.
* `LawrenceKrammer.rep q t n`: the representation, a homomorphism from `CatLib.ArtinBraid.GroupOn n` to
  the group `GL _ R` of invertible matrices indexed by the pairs `(j, k)`, `j < k < n`.
-/

namespace CatLib.LawrenceKrammer

variable {R : Type*} [CommRing R]

/-- The matrix `genMatrix q t n i` of the Artin generator `σ i` as an invertible matrix, for
units `q` and `t`: a unit of the ring of matrices with rows and columns indexed by the pairs
`(j, k)`, `j < k < n`. Its inverse is `(t q³)⁻¹ (σ² + (q + t q² - 1) σ + (t q³ - q - t q²))`, by
the cubic relation `(σ - 1)(σ + q)(σ + t q²) = 0`. -/
noncomputable def genUnit (q t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :=
  Units.mk (genMatrix (q : R) (t : R) n i)
    (((t * q ^ 3)⁻¹ : Rˣ).val • genAdjoint (q : R) (t : R) n i)
    (by
      rw [Matrix.mul_smul, genMatrix_mul_genAdjoint, smul_smul, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
    (by
      rw [Matrix.smul_mul, genAdjoint_mul_genMatrix, smul_smul, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])

/-- The Lawrence–Krammer representation of the braid group on `n` strands, in matrix form, with
parameters two units `q`, `t` of a commutative ring `R`: the homomorphism from `B_n` to the
invertible matrices over `R` with rows and columns indexed by the pairs `(j, k)`, `j < k < n`,
that sends each Artin generator `σ i` to the matrix `genMatrix q t n i` of Theorem 4.1. Over
the ring of Laurent polynomials in two indeterminates `q`, `t` with integer coefficients this is
the action of `B_n` on the basis `v_{j,k}` of the theorem.

See more: bigelow-braid-groups-linear p.10
Convention: generators and basis vectors are numbered from 0 and the case `i = k - 1 ≠ j` carries `-(q² - q) t`, as for `genMatrix`; the ring and the units `q`, `t` are arbitrary, the source's case being the Laurent polynomials in `q` and `t` over the integers. -/
noncomputable def rep (q t : Rˣ) (n : ℕ) :=
  CatLib.ArtinBraid.GroupOn.lift (genUnit q t n)
    (fun _ _ h => Units.ext (genMatrix_comm (q : R) (t : R) h))
    (fun _ _ h => Units.ext (genMatrix_braid (q : R) (t : R) h))

end CatLib.LawrenceKrammer

/-!
# First lemmas on the Lawrence–Krammer representation

Values on the Artin generators.
-/

namespace CatLib.LawrenceKrammer

variable {R : Type*} [CommRing R]

/-- The Lawrence–Krammer representation sends the generator `σ i` to `genUnit q t n i`. -/
@[simp]
theorem rep_σ (q t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    rep q t n (CatLib.ArtinBraid.GroupOn.σ i) = genUnit q t n i :=
  by simp [rep]

/-- The matrix of the generator `σ i` in the Lawrence–Krammer representation. -/
theorem rep_σ_val (q t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    (rep q t n (CatLib.ArtinBraid.GroupOn.σ i) : Matrix _ _ R) = genMatrix (q : R) (t : R) n i := by
  rw [rep_σ]
  rfl

end CatLib.LawrenceKrammer
