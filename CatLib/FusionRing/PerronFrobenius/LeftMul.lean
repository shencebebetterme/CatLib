/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionRing.PerronFrobenius.Eigenvalue
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.TensorProduct.Free

@[expose] public section
/-! # Largest eigenvalues of left multiplications in a ring with a `ℤ`-basis -/

open Module Matrix
open scoped TensorProduct

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

section Matrices

variable [Fintype ι] [DecidableEq ι]

/-- Left multiplication in a ring with a finite `ℤ`-basis, as a ring homomorphism to real
matrices: the entry `(k, j)` of the matrix of `x` is the coordinate at `k` of `x * b j`. -/
noncomputable def leftMulReal (b : Basis ι ℤ A) : A →+* Matrix ι ι ℝ :=
  (Int.castRingHom ℝ).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom

/-- The entries of the real matrix of left multiplication. -/
theorem leftMulReal_apply (b : Basis ι ℤ A) (x : A) (k j : ι) :
    leftMulReal b x k j = (b.repr (x * b j) k : ℝ) := by
  simp [leftMulReal, Algebra.leftMulMatrix_eq_repr_mul]

/-- The matrix of the base change to `ℝ` of left multiplication by `x`, in the basis induced by
`b`, is `leftMulReal b x`. -/
theorem toMatrix_baseChange_mul (b : Basis ι ℤ A) (x : A) :
    LinearMap.toMatrix (Algebra.TensorProduct.basis ℝ b) (Algebra.TensorProduct.basis ℝ b)
      ((LinearMap.mul ℤ A x).baseChange ℝ) = leftMulReal b x := by
  rw [LinearMap.toMatrix_baseChange]
  ext k j
  simp [leftMulReal, Algebra.leftMulMatrix_eq_repr_mul, LinearMap.toMatrix_apply]

/-- Right multiplication in a ring with a finite `ℤ`-basis, as a real matrix: the entry `(k, j)`
of the matrix of `y` is the coordinate at `k` of `b j * y`. -/
noncomputable def rightMulReal (b : Basis ι ℤ A) (y : A) : Matrix ι ι ℝ :=
  (LinearMap.toMatrix b b (LinearMap.mulRight ℤ y)).map (Int.castRingHom ℝ)

/-- The entries of the real matrix of right multiplication. -/
theorem rightMulReal_apply (b : Basis ι ℤ A) (y : A) (k j : ι) :
    rightMulReal b y k j = (b.repr (b j * y) k : ℝ) := by
  simp [rightMulReal, LinearMap.toMatrix_apply]

/-- The real matrix of left multiplication is the matrix of the linear map `LinearMap.mulLeft`
with its entries cast to the reals. -/
theorem leftMulReal_eq_map (b : Basis ι ℤ A) (x : A) :
    leftMulReal b x = (LinearMap.toMatrix b b (LinearMap.mulLeft ℤ x)).map (Int.castRingHom ℝ) := by
  ext k j
  simp [leftMulReal_apply, Algebra.leftMulMatrix_eq_repr_mul]

/-- Left and right multiplications commute: so do their real matrices. -/
theorem leftMulReal_mul_rightMulReal (b : Basis ι ℤ A) (x y : A) :
    leftMulReal b x * rightMulReal b y = rightMulReal b y * leftMulReal b x := by
  rw [leftMulReal_eq_map, rightMulReal, ← Matrix.map_mul, ← Matrix.map_mul,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 2
  ext z
  simp [mul_assoc]

/-- For an element `x` of a ring with a finite nonempty `ℤ`-basis whose products `x * b j` have
coordinates `≥ 0`, the supremum of the eigenvalues `≥ 0` of left multiplication by `x` on
`ℝ ⊗ A` is the Perron root of the real matrix of left multiplication by `x`. -/
theorem sSup_eigenvalues_mul_eq_perronRoot [Nonempty ι] (b : Basis ι ℤ A) (x : A)
    (hx : ∀ j k, 0 ≤ b.repr (x * b j) k) :
    sSup {r : ℝ | 0 ≤ r ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r}
      = PerronFrobenius.perronRoot (leftMulReal b x) := by
  rw [PerronFrobenius.sSup_eigenvalues_eq_perronRoot (Algebra.TensorProduct.basis ℝ b)
    ((LinearMap.mul ℤ A x).baseChange ℝ), toMatrix_baseChange_mul]
  intro k j
  rw [toMatrix_baseChange_mul, leftMulReal_apply]
  exact_mod_cast hx j k

end Matrices

section Computing

/-- **Computing lemma, left eigenvector.**  Let `x` be an element of a ring with a finite
nonempty `ℤ`-basis `b` whose products `x * b j` have coordinates `≥ 0`, and `d` a function on
the index set with values `> 0` such that `∑ k, (b.repr (x * b j) k) * d k = r * d j` for all
`j`.  Then `r` is the supremum of the eigenvalues `≥ 0` of left multiplication by `x` on
`ℝ ⊗ A`. -/
theorem sSup_eigenvalues_mul_eq_of_pos_left [Fintype ι] [Nonempty ι] (b : Basis ι ℤ A) (x : A)
    (hx : ∀ j k, 0 ≤ b.repr (x * b j) k) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (r : ℝ)
    (h : ∀ j, ∑ k, (b.repr (x * b j) k : ℝ) * d k = r * d j) :
    sSup {s : ℝ | 0 ≤ s ∧ Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) s}
      = r := by
  classical
  have hnn : ∀ k j, 0 ≤ leftMulReal b x k j := fun k j => by
    rw [leftMulReal_apply]
    exact_mod_cast hx j k
  rw [sSup_eigenvalues_mul_eq_perronRoot b x hx, ← PerronFrobenius.perronRoot_transpose hnn]
  symm
  refine PerronFrobenius.eq_perronRoot_of_pos_eigenvector (fun k j => hnn j k) hd ?_
  funext j
  simp only [Matrix.mulVec, dotProduct, leftMulReal_apply, Pi.smul_apply, smul_eq_mul]
  exact h j

/-- Two additive maps from a ring with a `ℤ`-basis to the reals that agree on the basis are
equal. -/
theorem addMonoidHom_ext_basis (b : Basis ι ℤ A) {f g : A →+ ℝ} (h : ∀ i, f (b i) = g (b i))
    (x : A) : f x = g x := by
  have : f.toIntLinearMap = g.toIntLinearMap := b.ext fun i => h i
  exact congrArg (fun F : A →ₗ[ℤ] ℝ => F x) this

/-- A ring homomorphism to the reals is determined on a finite basis:
`∑ k, (b.repr z k) * χ (b k) = χ z`. -/
theorem sum_repr_mul_map [Fintype ι] (b : Basis ι ℤ A) (χ : A →+* ℝ) (z : A) :
    ∑ k, (b.repr z k : ℝ) * χ (b k) = χ z := by
  conv_rhs => rw [← b.sum_repr z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zsmul_eq_mul, map_mul χ, map_intCast χ]

/-- A ring homomorphism to the reals is compatible with the structure constants of a finite
basis: `∑ k, c i j k * χ (b k) = χ (b i) * χ (b j)`. -/
theorem sum_repr_mul_ringHom [Fintype ι] (b : Basis ι ℤ A) (χ : A →+* ℝ) (i j : ι) :
    ∑ k, (b.repr (b i * b j) k : ℝ) * χ (b k) = χ (b i) * χ (b j) := by
  rw [sum_repr_mul_map, map_mul]

/-- A ring with an empty `ℤ`-basis is trivial. -/
theorem subsingleton_of_isEmpty [IsEmpty ι] (b : Basis ι ℤ A) : Subsingleton A :=
  b.repr.toEquiv.subsingleton

/-- The matrix of left multiplication by an element with coordinates `≥ 0`, in a finite basis
whose products have coordinates `≥ 0`, has entries `≥ 0`. -/
theorem repr_mul_basis_nonneg [Finite ι] (b : Basis ι ℤ A)
    (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) {x : A} (hx : ∀ i, 0 ≤ b.repr x i) (j k : ι) :
    0 ≤ b.repr (x * b j) k := by
  classical
  cases nonempty_fintype ι
  conv_rhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [smul_mul_assoc, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (hx i) (hb i j k)

end Computing

namespace PerronMap

section Basis

variable (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) (D : A →+ ℝ)
  (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})

include hb hD

/-- **Computing lemma.**  Let `b` be a finite basis whose products have coordinates `≥ 0`, `D` an
additive map whose value at each `b i` is the largest eigenvalue `≥ 0` of left multiplication by
`b i`, and `d` a function with values `> 0` such that `∑ k, c i j k * d k = d i * d j`, where
`c i j k` is the coordinate at `k` of `b i * b j`.  Then `D (b i) = d i`. -/
theorem basis_eq_of_pos [Fintype ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, ∑ k, (b.repr (b i * b j) k : ℝ) * d k = d i * d j) (i : ι) : D (b i) = d i := by
  have : Nonempty ι := ⟨i⟩
  rw [hD i]
  exact sSup_eigenvalues_mul_eq_of_pos_left b (b i) (fun j k => hb i j k) d hd (d i) (h i)

/-- **A positive character is the Perron map.**  Let `b` be a finite basis whose products have
coordinates `≥ 0` and `D` an additive map whose value at each `b i` is the largest eigenvalue
`≥ 0` of left multiplication by `b i`.  If `χ : A →+* ℝ` is a ring homomorphism with
`χ (b i) > 0` for all `i`, then `D x = χ x` for every `x`. -/
theorem eq_of_ringHom_pos [Finite ι] (χ : A →+* ℝ) (hχ : ∀ i, 0 < χ (b i)) (x : A) :
    D x = χ x := by
  cases nonempty_fintype ι
  refine addMonoidHom_ext_basis b (g := χ.toAddMonoidHom) (fun i => ?_) x
  exact basis_eq_of_pos b hb D hD (fun i => χ (b i)) hχ (sum_repr_mul_ringHom b χ) i

end Basis

section Transitive

variable (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k)
  (ht : ∀ x z : ι, (∃ y, b.repr (b x * b y) z ≠ 0) ∧ ∃ y, b.repr (b y * b x) z ≠ 0)

include hb

/-- The matrix of left multiplication by a basis element has entries `≥ 0`. -/
theorem leftMulReal_basis_nonneg [Fintype ι] [DecidableEq ι] (i k j : ι) :
    0 ≤ leftMulReal b (b i) k j := by
  rw [leftMulReal_apply]
  exact_mod_cast hb i j k

include ht

/-- In a transitive ring, the matrix of right multiplication by the sum of the basis elements
has entries `> 0`. -/
theorem rightMulReal_sum_pos [Fintype ι] [DecidableEq ι] (k j : ι) :
    0 < rightMulReal b (∑ i, b i) k j := by
  rw [rightMulReal_apply, Finset.mul_sum, map_sum]
  obtain ⟨y, hy⟩ := (ht j k).1
  have h : (0 : ℤ) < (∑ i, b.repr (b j * b i)) k := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_pos' (fun i _ => hb j i k)
      ⟨y, Finset.mem_univ y, lt_of_le_of_ne (hb j y k) (Ne.symm hy)⟩
  exact_mod_cast h

/-- In a transitive ring, the matrix of left multiplication by the sum of the basis elements has
entries `> 0`. -/
theorem leftMulReal_sum_pos [Fintype ι] [DecidableEq ι] (k j : ι) :
    0 < leftMulReal b (∑ i, b i) k j := by
  rw [leftMulReal_apply, Finset.sum_mul, map_sum]
  obtain ⟨y, hy⟩ := (ht j k).2
  have h : (0 : ℤ) < (∑ i, b.repr (b i * b j)) k := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_pos' (fun i _ => hb i j k)
      ⟨y, Finset.mem_univ y, lt_of_le_of_ne (hb y j k) (Ne.symm hy)⟩
  exact_mod_cast h

/-- **Existence of the dimension character.**  Let `b` be a finite nonempty basis of a ring `A`
whose products have coordinates `≥ 0` and which is transitive.  There are a vector `r` with
entries `> 0` and sum `1` and a ring homomorphism `χ : A →+* ℝ` with `χ (b i) > 0` such that
left multiplication by every `x` sends `r` to `χ x • r`. -/
theorem exists_pos_vector_ringHom [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ (r : ι → ℝ) (χ : A →+* ℝ), (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧ (∀ i, 0 < χ (b i)) ∧
      ∀ x, leftMulReal b x *ᵥ r = χ x • r := by
  set M := rightMulReal b (∑ i, b i) with hM
  have hMpos : ∀ k j, 0 < M k j := rightMulReal_sum_pos b hb ht
  obtain ⟨r, hr, hrpos, hreq, -⟩ := PerronFrobenius.exists_pos_eigenvector hMpos
  have hrsum : ∑ i, r i = 1 := hr.2
  set d : A → ℝ := fun x => ∑ i, (leftMulReal b x *ᵥ r) i with hd
  have key : ∀ x, leftMulReal b x *ᵥ r = d x • r := by
    intro x
    have h1 : M *ᵥ (leftMulReal b x *ᵥ r)
        = PerronFrobenius.perronRoot M • (leftMulReal b x *ᵥ r) := by
      rw [Matrix.mulVec_mulVec, hM, ← leftMulReal_mul_rightMulReal, ← Matrix.mulVec_mulVec,
        ← hM, hreq, Matrix.mulVec_smul]
    obtain ⟨c, hc⟩ := PerronFrobenius.eigenvector_unique hMpos hrpos hreq h1
    have hdc : d x = c := by
      simp only [hd, hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrsum, mul_one]
    rw [hdc, hc]
  have hd1 : d 1 = 1 := by
    simp only [hd, map_one, Matrix.one_mulVec, hrsum]
  have hdmul : ∀ x y, d (x * y) = d x * d y := by
    intro x y
    have h2 : leftMulReal b (x * y) *ᵥ r = (d x * d y) • r := by
      rw [map_mul, ← Matrix.mulVec_mulVec, key y, Matrix.mulVec_smul, key x, smul_smul, mul_comm]
    have h3 := key (x * y)
    rw [h2] at h3
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h4 := congrFun h3 i
    simp only [Pi.smul_apply, smul_eq_mul] at h4
    exact (mul_right_cancel₀ (hrpos i).ne' h4).symm
  have hdadd : ∀ x y, d (x + y) = d x + d y := by
    intro x y
    simp only [hd, map_add, Matrix.add_mulVec, Pi.add_apply, Finset.sum_add_distrib]
  have hd0 : d 0 = 0 := by
    simp only [hd, map_zero, Matrix.zero_mulVec, Pi.zero_apply, Finset.sum_const_zero]
  let χ : A →+* ℝ :=
    { toFun := d
      map_one' := hd1
      map_mul' := hdmul
      map_zero' := hd0
      map_add' := hdadd }
  refine ⟨r, χ, hrpos, hrsum, fun i => ?_, key⟩
  change 0 < d (b i)
  obtain ⟨k⟩ := ‹Nonempty ι›
  obtain ⟨y, hy⟩ := (ht i k).1
  have hpos : 0 < (leftMulReal b (b i) *ᵥ r) k := by
    simp only [Matrix.mulVec, dotProduct]
    have hyk : 0 < leftMulReal b (b i) k y := by
      rw [leftMulReal_apply]
      exact_mod_cast lt_of_le_of_ne (hb i y k) (Ne.symm hy)
    calc 0 < leftMulReal b (b i) k y * r y := mul_pos hyk (hrpos y)
      _ ≤ ∑ j, leftMulReal b (b i) k j * r j :=
          Finset.single_le_sum (f := fun j => leftMulReal b (b i) k j * r j)
            (fun j _ => mul_nonneg (leftMulReal_basis_nonneg b hb i k j) (hrpos j).le)
            (Finset.mem_univ y)
  rw [key (b i)] at hpos
  simp only [Pi.smul_apply, smul_eq_mul] at hpos
  exact pos_of_mul_pos_left hpos (hrpos k).le

variable (D : A →+ ℝ)
  (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})

include hD

/-- In a transitive ring there is a vector `r` with entries `> 0` and sum `1` which left
multiplication by every `x` multiplies by `D x`. -/
theorem exists_pos_vector [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧ ∀ x, leftMulReal b x *ᵥ r = D x • r := by
  obtain ⟨r, χ, hr, hsum, hχ, h⟩ := exists_pos_vector_ringHom b hb ht
  refine ⟨r, hr, hsum, fun x => ?_⟩
  rw [eq_of_ringHom_pos b hb D hD χ hχ x]
  exact h x

/-- **The Perron map is multiplicative** in a transitive ring. -/
theorem map_mul [Finite ι] (x y : A) : D (x * y) = D x * D y := by
  classical
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := subsingleton_of_isEmpty b
    rw [Subsingleton.elim (x * y) 0, Subsingleton.elim x 0, _root_.map_zero, zero_mul]
  · obtain ⟨r, χ, -, -, hχ, -⟩ := exists_pos_vector_ringHom b hb ht
    simp only [eq_of_ringHom_pos b hb D hD χ hχ, _root_.map_mul]

/-- **The Perron map sends `1` to `1`** in a transitive ring with a nonempty basis. -/
theorem map_one [Finite ι] [Nonempty ι] : D 1 = 1 := by
  classical
  cases nonempty_fintype ι
  obtain ⟨r, χ, -, -, hχ, -⟩ := exists_pos_vector_ringHom b hb ht
  rw [eq_of_ringHom_pos b hb D hD χ hχ, _root_.map_one]

/-- **Basis elements have positive value** under the Perron map of a transitive ring. -/
theorem basis_pos [Finite ι] (i : ι) : 0 < D (b i) := by
  classical
  cases nonempty_fintype ι
  have : Nonempty ι := ⟨i⟩
  obtain ⟨r, χ, -, -, hχ, -⟩ := exists_pos_vector_ringHom b hb ht
  rw [eq_of_ringHom_pos b hb D hD χ hχ]
  exact hχ i

/-- **Basis elements have value at least `1`** under the Perron map of a transitive ring. -/
theorem one_le_basis [Finite ι] (i : ι) : 1 ≤ D (b i) := by
  classical
  cases nonempty_fintype ι
  have : Nonempty ι := ⟨i⟩
  obtain ⟨r, hr, -, h⟩ := exists_pos_vector b hb ht D hD
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨y, hy⟩ := (ht i k).1
  have hL : ∀ j, 0 ≤ leftMulReal b (b i) k j := leftMulReal_basis_nonneg b hb i k
  have h1 : (1 : ℝ) ≤ ∑ j, leftMulReal b (b i) k j := by
    have hy' : (1 : ℝ) ≤ leftMulReal b (b i) k y := by
      rw [leftMulReal_apply]
      have : (1 : ℤ) ≤ b.repr (b i * b y) k :=
        Int.add_one_le_iff.mpr (lt_of_le_of_ne (hb i y k) (Ne.symm hy))
      exact_mod_cast this
    exact hy'.trans (Finset.single_le_sum (f := fun j => leftMulReal b (b i) k j)
      (fun j _ => hL j) (Finset.mem_univ y))
  have h2 : (∑ j, leftMulReal b (b i) k j) * r k ≤ D (b i) * r k := by
    have h3 := congrFun (h (b i)) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h3
    rw [← h3, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (hL j)
  exact h1.trans (le_of_mul_le_mul_right h2 (hr k))

/-- **Uniqueness of the dimension character.**  In a transitive ring, a ring homomorphism to the
reals with values `≥ 0` on the basis is the Perron map. -/
theorem eq_of_ringHom_nonneg [Finite ι] (χ : A →+* ℝ) (hχ : ∀ i, 0 ≤ χ (b i)) (x : A) :
    D x = χ x := by
  classical
  cases nonempty_fintype ι
  set N := leftMulReal b (∑ i, b i) with hN
  have hNpos : ∀ k j, 0 < Nᵀ k j := fun k j => leftMulReal_sum_pos b hb ht j k
  have hv0 : (fun k => χ (b k)) ≠ 0 := by
    intro h0
    have h1 := sum_repr_mul_map b χ 1
    have h2 : ∀ k, χ (b k) = 0 := fun k => congrFun h0 k
    simp only [h2, mul_zero, Finset.sum_const_zero, _root_.map_one] at h1
    exact zero_ne_one h1
  have heq : Nᵀ *ᵥ (fun k => χ (b k)) = χ (∑ i, b i) • fun k => χ (b k) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
      hN, leftMulReal_apply]
    rw [sum_repr_mul_map b χ, _root_.map_mul]
  exact eq_of_ringHom_pos b hb D hD χ
    (PerronFrobenius.pos_of_nonneg_eigenvector hNpos hχ hv0 heq).2 x

/-- **The value of the Perron map at an element with coordinates `≥ 0`** in a transitive ring
with a nonempty basis is the largest eigenvalue `≥ 0` of its left multiplication. -/
theorem eq_sSup_of_nonneg [Finite ι] [Nonempty ι] {x : A} (hx : ∀ i, 0 ≤ b.repr x i) :
    D x = sSup {r : ℝ | 0 ≤ r ∧
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r} := by
  classical
  cases nonempty_fintype ι
  obtain ⟨r, hr, -, h⟩ := exists_pos_vector b hb ht D hD
  have hnn : ∀ j k, 0 ≤ b.repr (x * b j) k := repr_mul_basis_nonneg b hb hx
  rw [sSup_eigenvalues_mul_eq_perronRoot b x hnn]
  refine PerronFrobenius.eq_perronRoot_of_pos_eigenvector (fun k j => ?_) hr (h x)
  rw [leftMulReal_apply]
  exact_mod_cast hnn j k

/-- **Invariance under anti-automorphisms.**  In a transitive ring, the Perron map is invariant
under every additive map `σ` that reverses products, fixes `1` and sends basis elements to basis
elements. -/
theorem antiHom [Finite ι] (σ : A →+ A) (h1 : σ 1 = 1) (hmul : ∀ x y, σ (x * y) = σ y * σ x)
    (hσ : ∀ i, ∃ j, σ (b i) = b j) (x : A) : D (σ x) = D x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := subsingleton_of_isEmpty b
    rw [Subsingleton.elim (σ x) x]
  let χ : A →+* ℝ :=
    { toFun := fun z => D (σ z)
      map_one' := by rw [h1, map_one b hb ht D hD]
      map_mul' := fun y z => by rw [hmul, map_mul b hb ht D hD, mul_comm]
      map_zero' := by rw [_root_.map_zero, _root_.map_zero]
      map_add' := fun y z => by rw [_root_.map_add, _root_.map_add] }
  refine (eq_of_ringHom_pos b hb D hD χ (fun i => ?_) x).symm
  obtain ⟨j, hj⟩ := hσ i
  change 0 < D (σ (b i))
  rw [hj]
  exact basis_pos b hb ht D hD j

end Transitive

end PerronMap

end ZPlusRingB
