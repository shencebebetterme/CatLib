/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.PerronFrobenius.LeftMul.
-/
module
public import CatLib.FusionRing.PerronFrobenius.Integer
public import CatLib.FusionRing.PerronFrobenius.LeftMul

@[expose] public section
/-! # Largest eigenvalues of left multiplications in a ring with a `ℤ`-basis -/

open Module Matrix
open scoped TensorProduct

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

section Matrices

variable [Fintype ι] [DecidableEq ι]

/-- The real matrix of left multiplication is the integer matrix of left multiplication with its
entries cast to the reals. -/
theorem leftMulReal_eq_map_leftMulMatrix (b : Basis ι ℤ A) (x : A) :
    leftMulReal b x = (Algebra.leftMulMatrix b x).map (Int.castRingHom ℝ) :=
  rfl

/-- The matrix of right multiplication by `1` is the identity matrix. -/
theorem rightMulReal_one (b : Basis ι ℤ A) : rightMulReal b 1 = 1 := by
  ext k j
  simp [rightMulReal_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- The matrix of right multiplication by a sum is the sum of the matrices. -/
theorem rightMulReal_add (b : Basis ι ℤ A) (y z : A) :
    rightMulReal b (y + z) = rightMulReal b y + rightMulReal b z := by
  ext k j
  simp [rightMulReal_apply, mul_add]

/-- The matrix of right multiplication by a product is the product of the matrices in the
opposite order. -/
theorem rightMulReal_mul (b : Basis ι ℤ A) (y z : A) :
    rightMulReal b (y * z) = rightMulReal b z * rightMulReal b y := by
  rw [rightMulReal, rightMulReal, rightMulReal, ← Matrix.map_mul, ← LinearMap.toMatrix_comp,
    LinearMap.mulRight_mul]

end Matrices

namespace PerronMap

section Basis

variable (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) (D : A →+ ℝ)
  (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})

include hb hD

/-- The value of the Perron map at a basis element is the Perron root of the integer matrix of
its left multiplication. -/
theorem basis_eq_perronRoot [Fintype ι] [DecidableEq ι] (i : ι) :
    D (b i)
      = PerronFrobenius.perronRoot ((Algebra.leftMulMatrix b (b i)).map (Int.castRingHom ℝ)) := by
  have : Nonempty ι := ⟨i⟩
  rw [hD i, sSup_eigenvalues_mul_eq_perronRoot b (b i) (fun j k => hb i j k),
    leftMulReal_eq_map_leftMulMatrix]

/-- The value of the Perron map at a basis element is an algebraic integer. -/
theorem isIntegral_basis [Finite ι] (i : ι) : IsIntegral ℤ (D (b i)) := by
  classical
  cases nonempty_fintype ι
  have : Nonempty ι := ⟨i⟩
  rw [basis_eq_perronRoot b hb D hD i]
  refine PerronFrobenius.isIntegral_perronRoot _ fun k j => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact hb i j k

end Basis

section Transitive

variable (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k)
  (ht : ∀ x z : ι, (∃ y, b.repr (b x * b y) z ≠ 0) ∧ ∃ y, b.repr (b y * b x) z ≠ 0)

include hb

/-- The matrix of right multiplication by a basis element has entries `≥ 0`. -/
theorem rightMulReal_basis_nonneg [Fintype ι] [DecidableEq ι] (i k j : ι) :
    0 ≤ rightMulReal b (b i) k j := by
  rw [rightMulReal_apply]
  exact_mod_cast hb j i k

include ht

/-- **Uniqueness of the regular vector.**  In a transitive ring, let `r` be a vector with
entries `> 0` that left multiplication by the sum of the basis elements multiplies by `μ`.  Then
every vector `w` with the same property is a multiple of `r`. -/
theorem regular_vector_unique [Fintype ι] [DecidableEq ι] {r w : ι → ℝ} {μ : ℝ}
    (hr : ∀ i, 0 < r i) (hreq : leftMulReal b (∑ i, b i) *ᵥ r = μ • r)
    (hweq : leftMulReal b (∑ i, b i) *ᵥ w = μ • w) : ∃ c : ℝ, w = c • r :=
  PerronFrobenius.eigenvector_unique (fun k j => leftMulReal_sum_pos b hb ht k j) hr hreq hweq

variable (D : A →+ ℝ)
  (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})

include hD

/-- The Perron map of a transitive ring with a nonempty basis, as a ring homomorphism to the
reals. -/
noncomputable def ringHom [Finite ι] [Nonempty ι] : A →+* ℝ :=
  { D with
    map_one' := map_one b hb ht D hD
    map_mul' := map_mul b hb ht D hD }

/-- The ring homomorphism `ringHom` has the values of `D`. -/
theorem ringHom_apply [Finite ι] [Nonempty ι] (x : A) : ringHom b hb ht D hD x = D x :=
  rfl

/-- **Values of the Perron map are algebraic integers** in a transitive ring with a nonempty
basis. -/
theorem isIntegral [Finite ι] [Nonempty ι] (x : A) : IsIntegral ℤ (D x) := by
  have : Module.Finite ℤ A := Module.Finite.of_basis b
  have hx : IsIntegral ℤ x := IsIntegral.of_finite ℤ x
  rw [← ringHom_apply b hb ht D hD]
  exact hx.map (ringHom b hb ht D hD).toIntAlgHom

/-- **Existence of the regular vector.**  In a transitive ring with a nonempty basis there is a
vector `r` with entries `> 0` and sum `1` such that left multiplication by every `x` and right
multiplication by every `y` multiply `r` by `D x` and by `D y`: the coordinates of a regular
element. -/
theorem exists_regular_vector [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      (∀ x, leftMulReal b x *ᵥ r = D x • r) ∧ ∀ y, rightMulReal b y *ᵥ r = D y • r := by
  obtain ⟨r, hr, hsum, h⟩ := exists_pos_vector b hb ht D hD
  refine ⟨r, hr, hsum, h, ?_⟩
  set d : A → ℝ := fun y => ∑ i, (rightMulReal b y *ᵥ r) i with hd
  have key : ∀ y, rightMulReal b y *ᵥ r = d y • r := by
    intro y
    have h1 : leftMulReal b (∑ i, b i) *ᵥ (rightMulReal b y *ᵥ r)
        = D (∑ i, b i) • (rightMulReal b y *ᵥ r) := by
      rw [Matrix.mulVec_mulVec, leftMulReal_mul_rightMulReal, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul]
    obtain ⟨c, hc⟩ := regular_vector_unique b hb ht hr (h _) h1
    have hdc : d y = c := by
      simp only [hd, hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
    rw [hdc, hc]
  have hd1 : d 1 = 1 := by
    simp only [hd, rightMulReal_one, Matrix.one_mulVec, hsum]
  have hdmul : ∀ x y, d (x * y) = d x * d y := by
    intro x y
    have h2 : rightMulReal b (x * y) *ᵥ r = (d x * d y) • r := by
      rw [rightMulReal_mul, ← Matrix.mulVec_mulVec, key x, Matrix.mulVec_smul, key y, smul_smul]
    have h3 := key (x * y)
    rw [h2] at h3
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h4 := congrFun h3 i
    simp only [Pi.smul_apply, smul_eq_mul] at h4
    exact (mul_right_cancel₀ (hr i).ne' h4).symm
  have hdadd : ∀ x y, d (x + y) = d x + d y := by
    intro x y
    simp only [hd, rightMulReal_add, Matrix.add_mulVec, Pi.add_apply, Finset.sum_add_distrib]
  have hd0 : d 0 = 0 := by
    have h5 := hdadd 0 0
    rw [add_zero] at h5
    linarith
  let χ : A →+* ℝ :=
    { toFun := d
      map_one' := hd1
      map_mul' := hdmul
      map_zero' := hd0
      map_add' := hdadd }
  have hχ : ∀ i, 0 ≤ χ (b i) := by
    intro i
    change 0 ≤ d (b i)
    exact Finset.sum_nonneg fun k _ => by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (rightMulReal_basis_nonneg b hb i k j) (hr j).le
  intro y
  rw [eq_of_ringHom_nonneg b hb ht D hD χ hχ y]
  exact key y

end Transitive

end PerronMap

end ZPlusRingB
