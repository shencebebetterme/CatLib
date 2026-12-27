/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/BMW/SiteMatrix, Lemmas/BMW/AdjointDatum.
-/
module

public import CatLib.BraidGroup.BMW.Datum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import CatLib.BraidGroup.BMW.Extend
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# The matrices of a Birman–Murakami–Wenzl braiding datum

For a braiding datum over a field `F` we form the matrices of the braiding `X` and of the
composite `E` of the cap and the cup, on the index type `ι × ι`, and the matrices of these
operators acting on the first two or the last two of three tensor factors, on the index type
`(ι × ι) × ι`. The coordinate relations of the datum become the relations of the
Birman–Murakami–Wenzl algebra in the Dubrovnik form: the quadratic relation, the absorption
relations `X E = E X = a⁻¹ E`, `E E = δ E`, the braid relation and the tangle relations
between neighbouring positions. The last part contains the relations between the braiding,
`E` and the charge that make the weighted trace a Markov trace.
-/

open Finset

namespace CatLib.BMW

namespace Datum

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum F F ι)

/-- The matrix of the braiding. -/
def matX : Matrix (ι × ι) (ι × ι) F := Matrix.of fun p r => d.X p.1 p.2 r.1 r.2

/-- The matrix of the composite of the cap and the cup. -/
def matE : Matrix (ι × ι) (ι × ι) F := Matrix.of fun p r => d.C p.1 p.2 * d.D r.1 r.2

/-- The loop value `1 + (a - a⁻¹) / (q - q⁻¹)` of the datum. -/
def loopValue : F := 1 + (d.a - d.a⁻¹) / (d.q - d.q⁻¹)

/-- The quadratic relation of the braiding matrix. -/
theorem matX_mul_matX : d.matX * d.matX =
    1 + (d.q - d.q⁻¹) • d.matX - ((d.q - d.q⁻¹) * d.a⁻¹) • d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matX, matE, Matrix.of_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  exact d.quad x y u v

/-- The braiding matrix absorbs into `E` on the left. -/
theorem matX_mul_matE : d.matX * d.matE = d.a⁻¹ • d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matX, matE, Matrix.of_apply,
    Matrix.smul_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [d.twist_cup x y]
  simp [mul_assoc]

/-- The braiding matrix absorbs into `E` on the right. -/
theorem matE_mul_matX : d.matE * d.matX = d.a⁻¹ • d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matX, matE, Matrix.of_apply,
    Matrix.smul_apply, mul_assoc, ← Finset.mul_sum]
  rw [d.twist_cap u v]
  simp [mul_left_comm]

/-- The square of `E` is the loop value times `E`. -/
theorem matE_mul_matE : d.matE * d.matE = d.loopValue • d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matE, Matrix.of_apply, Matrix.smul_apply,
    loopValue]
  have h := d.loop
  calc ∑ p, ∑ r, d.C x y * d.D p r * (d.C p r * d.D u v)
      = d.C x y * (∑ p, ∑ r, d.D p r * d.C p r) * d.D u v := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [h]; simp; ring

/-- A matrix on pairs acting on the first two of three indices. -/
def matL (M : Matrix (ι × ι) (ι × ι) F) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) F :=
  Matrix.of fun p r => if p.2 = r.2 then M p.1 r.1 else 0

/-- A matrix on pairs acting on the last two of three indices. -/
def matR (M : Matrix (ι × ι) (ι × ι) F) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) F :=
  Matrix.of fun p r => if p.1.1 = r.1.1 then M (p.1.2, p.2) (r.1.2, r.2) else 0

/-- The cup on the first two of three indices. -/
def matC₁ : Matrix ((ι × ι) × ι) ι F :=
  Matrix.of fun p t => if p.2 = t then d.C p.1.1 p.1.2 else 0

/-- The cup on the last two of three indices. -/
def matC₂ : Matrix ((ι × ι) × ι) ι F :=
  Matrix.of fun p u => if p.1.1 = u then d.C p.1.2 p.2 else 0

/-- The cap on the first two of three indices. -/
def matD₁ : Matrix ι ((ι × ι) × ι) F :=
  Matrix.of fun w r => if w = r.2 then d.D r.1.1 r.1.2 else 0

/-- The cap on the last two of three indices. -/
def matD₂ : Matrix ι ((ι × ι) × ι) F :=
  Matrix.of fun x r => if x = r.1.1 then d.D r.1.2 r.2 else 0

/-- `E` on the first two indices is the cup on these indices after the cap. -/
theorem matL_matE : matL d.matE = d.matC₁ * d.matD₁ := by
  ext ⟨⟨x, y⟩, w⟩ ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, matL, matE, matC₁, matD₁]

/-- `E` on the last two indices is the cup on these indices after the cap. -/
theorem matR_matE : matR d.matE = d.matC₂ * d.matD₂ := by
  ext ⟨⟨x, y⟩, w⟩ ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, matR, matE, matC₂, matD₂]

/-- The first snake identity as a matrix product. -/
theorem matD₁_mul_matC₂ : d.matD₁ * d.matC₂ = 1 := by
  ext w u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matC₂, matD₁, Matrix.one_apply]
  rw [d.snake_DC]
  simp only [eq_comm]

/-- The second snake identity as a matrix product. -/
theorem matD₂_mul_matC₁ : d.matD₂ * d.matC₁ = 1 := by
  ext w u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matC₁, matD₂, Matrix.one_apply]
  rw [d.snake_CD']

/-- Two braidings move the cup from the first two indices to the last two. -/
theorem matL_mul_matR_mul_matC₁ : matL d.matX * matR d.matX * d.matC₁ = d.matC₂ := by
  ext ⟨⟨x, y⟩, w⟩ t
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, matC₁, matC₂, Finset.sum_mul]
  rw [sum₃_swap, d.XXcup₁ x y w t]
  simp only [eq_comm]

/-- Two braidings move the cup from the last two indices to the first two. -/
theorem matR_mul_matL_mul_matC₂ : matR d.matX * matL d.matX * d.matC₂ = d.matC₁ := by
  ext ⟨⟨x, y⟩, w⟩ t
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, matC₁, matC₂, Finset.sum_mul]
  rw [sum₃_swap, d.XXcup'₁ x y w t]
  simp only [eq_comm]

/-- Two braidings move the cap from the first two indices to the last two. -/
theorem matD₁_mul_matR_mul_matL : d.matD₁ * matR d.matX * matL d.matX = d.matD₂ := by
  ext w ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, matD₁, matD₂, Finset.sum_mul]
  rw [sum₃_swap, d.capXX₁ w u v t]
  simp only [eq_comm]

/-- Two braidings move the cap from the last two indices to the first two. -/
theorem matD₂_mul_matL_mul_matR : d.matD₂ * matL d.matX * matR d.matX = d.matD₁ := by
  ext w ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, matD₁, matD₂, Finset.sum_mul]
  rw [sum₃_swap, d.capXX'₁ w u v t]
  simp only [eq_comm]

/-- A braiding between a cap and a cup on the first two indices is the scalar `a`. -/
theorem matD₁_mul_matR_mul_matC₁ :
    d.matD₁ * matR d.matX * d.matC₁ = d.a • (1 : Matrix ι ι F) := by
  ext w t
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matR, matX, matD₁, matC₁, Finset.sum_mul,
    Matrix.one_apply]
  rw [sum₃_swap, d.capXcup₃ w t]
  simp [eq_comm]

/-- A braiding between a cap and a cup on the last two indices is the scalar `a`. -/
theorem matD₂_mul_matL_mul_matC₂ :
    d.matD₂ * matL d.matX * d.matC₂ = d.a • (1 : Matrix ι ι F) := by
  ext w t
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matX, matD₂, matC₂, Finset.sum_mul,
    Matrix.one_apply]
  rw [sum₃_swap, d.capXcup'₃ w t]
  simp [eq_comm]

/-- The braid relation for the braiding matrix on three indices. -/
theorem matL_matX_braid : matL d.matX * matR d.matX * matL d.matX =
    matR d.matX * matL d.matX * matR d.matX := by
  ext ⟨⟨x, y⟩, w⟩ ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, Finset.sum_mul]
  rw [sum₃_swap]
  conv_rhs => rw [sum₃_swap]
  exact d.ybe x y w u v t

/-- The relation `E₁ E₂ E₁ = E₁`. -/
theorem matE_L_R_L : matL d.matE * matR d.matE * matL d.matE = matL d.matE := by
  rw [matL_matE, matR_matE]
  calc d.matC₁ * d.matD₁ * (d.matC₂ * d.matD₂) * (d.matC₁ * d.matD₁)
      = d.matC₁ * (d.matD₁ * d.matC₂) * (d.matD₂ * d.matC₁) * d.matD₁ := by
        simp only [Matrix.mul_assoc]
    _ = d.matC₁ * d.matD₁ := by
        rw [matD₁_mul_matC₂, matD₂_mul_matC₁, Matrix.mul_one, Matrix.mul_one]

/-- The relation `E₂ E₁ E₂ = E₂`. -/
theorem matE_R_L_R : matR d.matE * matL d.matE * matR d.matE = matR d.matE := by
  rw [matL_matE, matR_matE]
  calc d.matC₂ * d.matD₂ * (d.matC₁ * d.matD₁) * (d.matC₂ * d.matD₂)
      = d.matC₂ * (d.matD₂ * d.matC₁) * (d.matD₁ * d.matC₂) * d.matD₂ := by
        simp only [Matrix.mul_assoc]
    _ = d.matC₂ * d.matD₂ := by
        rw [matD₁_mul_matC₂, matD₂_mul_matC₁, Matrix.mul_one, Matrix.mul_one]

/-- The product `E₂ E₁` is the cup on the last two indices after the cap on the first two. -/
theorem matR_matE_mul_matL_matE : matR d.matE * matL d.matE = d.matC₂ * d.matD₁ := by
  rw [matL_matE, matR_matE]
  calc d.matC₂ * d.matD₂ * (d.matC₁ * d.matD₁)
      = d.matC₂ * (d.matD₂ * d.matC₁) * d.matD₁ := by simp only [Matrix.mul_assoc]
    _ = d.matC₂ * d.matD₁ := by rw [matD₂_mul_matC₁, Matrix.mul_one]

/-- The product `E₁ E₂` is the cup on the first two indices after the cap on the last two. -/
theorem matL_matE_mul_matR_matE : matL d.matE * matR d.matE = d.matC₁ * d.matD₂ := by
  rw [matL_matE, matR_matE]
  calc d.matC₁ * d.matD₁ * (d.matC₂ * d.matD₂)
      = d.matC₁ * (d.matD₁ * d.matC₂) * d.matD₂ := by simp only [Matrix.mul_assoc]
    _ = d.matC₁ * d.matD₂ := by rw [matD₁_mul_matC₂, Matrix.mul_one]

/-- The relation `X₁ X₂ E₁ = E₂ E₁`. -/
theorem matX_L_R_matE_L :
    matL d.matX * matR d.matX * matL d.matE = matR d.matE * matL d.matE := by
  rw [matR_matE_mul_matL_matE, matL_matE, ← Matrix.mul_assoc, matL_mul_matR_mul_matC₁]

/-- The relation `X₂ X₁ E₂ = E₁ E₂`. -/
theorem matX_R_L_matE_R :
    matR d.matX * matL d.matX * matR d.matE = matL d.matE * matR d.matE := by
  rw [matL_matE_mul_matR_matE, matR_matE, ← Matrix.mul_assoc, matR_mul_matL_mul_matC₂]

/-- The relation `E₁ X₂ X₁ = E₁ E₂`. -/
theorem matE_L_matX_R_L :
    matL d.matE * matR d.matX * matL d.matX = matL d.matE * matR d.matE := by
  rw [matL_matE_mul_matR_matE, matL_matE, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc d.matD₁, matD₁_mul_matR_mul_matL]

/-- The relation `E₂ X₁ X₂ = E₂ E₁`. -/
theorem matE_R_matX_L_R :
    matR d.matE * matL d.matX * matR d.matX = matR d.matE * matL d.matE := by
  rw [matR_matE_mul_matL_matE, matR_matE, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc d.matD₂, matD₂_mul_matL_mul_matR]

/-- The relation `E₁ X₂ E₁ = a E₁`. -/
theorem matE_L_matX_R_matE_L :
    matL d.matE * matR d.matX * matL d.matE = d.a • matL d.matE := by
  rw [matL_matE]
  calc d.matC₁ * d.matD₁ * matR d.matX * (d.matC₁ * d.matD₁)
      = d.matC₁ * (d.matD₁ * matR d.matX * d.matC₁) * d.matD₁ := by
        simp only [Matrix.mul_assoc]
    _ = d.a • (d.matC₁ * d.matD₁) := by
        rw [matD₁_mul_matR_mul_matC₁, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The relation `E₂ X₁ E₂ = a E₂`. -/
theorem matE_R_matX_L_matE_R :
    matR d.matE * matL d.matX * matR d.matE = d.a • matR d.matE := by
  rw [matR_matE]
  calc d.matC₂ * d.matD₂ * matL d.matX * (d.matC₂ * d.matD₂)
      = d.matC₂ * (d.matD₂ * matL d.matX * d.matC₂) * d.matD₂ := by
        simp only [Matrix.mul_assoc]
    _ = d.a • (d.matC₂ * d.matD₂) := by
        rw [matD₂_mul_matL_mul_matC₂, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The sum of the charges is the loop value. -/
theorem sum_μ : ∑ i, d.μ i = d.loopValue := by
  have h := d.loop'
  have h2 : ∀ i, ∑ j, d.C i j * d.D i j = d.μ i := fun i => by
    rw [d.charge i i]
    simp
  simp only [h2] at h
  rw [h, loopValue]
  simp

/-- The partial trace of the braiding against the charge is the scalar `a`. -/
theorem sum_X_mul_μ (x u : ι) : ∑ l, d.X x l u l * d.μ l = if x = u then d.a else 0 := by
  have h := d.capXcup' x u
  have h2 : ∑ i, ∑ j, ∑ l, d.C i j * d.D l j * d.X x l u i =
      ∑ i, ∑ l, (∑ j, d.C i j * d.D l j) * d.X x l u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
  rw [h2] at h
  simp only [d.charge, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    smul_eq_mul, mul_one] at h
  simp only [mul_comm (d.X _ _ _ _), h, eq_comm]

/-- The partial trace of `E` against the charge is the identity. -/
theorem sum_C_mul_D_mul_μ (x u : ι) :
    ∑ l, d.C x l * d.D u l * d.μ l = if x = u then 1 else 0 := by
  have h1 : ∀ l, d.D u l * d.μ l = (d.μ u)⁻¹ * d.D u l := fun l => by
    have h := d.charge_D u l
    rw [smul_eq_mul] at h
    have hu := d.hμ u
    field_simp
    linear_combination h
  have h2 : ∀ l, d.C x l * d.D u l * d.μ l = (d.μ u)⁻¹ * (d.C x l * d.D u l) := fun l => by
    rw [mul_assoc, h1]
    ring
  simp only [h2, ← Finset.mul_sum, d.charge x u]
  split_ifs with hxu
  · subst hxu
    simp [d.hμ x]
  · simp

/-- The braiding matrix commutes with the charge on both indices. -/
theorem matX_mul_diagonal : d.matX * Matrix.diagonal (fun p : ι × ι => d.μ p.1 * d.μ p.2) =
    Matrix.diagonal (fun p : ι × ι => d.μ p.1 * d.μ p.2) * d.matX := by
  ext ⟨x, y⟩ ⟨u, v⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h := d.charge_X x y u v
  simp only [smul_eq_mul] at h
  simp only [matX, Matrix.of_apply]
  rw [h, mul_comm]

/-- The matrix `E` commutes with the charge on both indices. -/
theorem matE_mul_diagonal : d.matE * Matrix.diagonal (fun p : ι × ι => d.μ p.1 * d.μ p.2) =
    Matrix.diagonal (fun p : ι × ι => d.μ p.1 * d.μ p.2) * d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h1 := d.charge_C x y
  have h2 := d.charge_D u v
  simp only [smul_eq_mul] at h1 h2
  simp only [matE, Matrix.of_apply]
  calc d.C x y * d.D u v * (d.μ u * d.μ v) = d.C x y * (d.μ u * d.μ v * d.D u v) := by ring
    _ = d.μ x * d.μ y * d.C x y * d.D u v := by rw [h2, h1]
    _ = d.μ x * d.μ y * (d.C x y * d.D u v) := by ring

end Datum

end CatLib.BMW

/-!
# Symmetric braiding data over the complex numbers

A braiding datum of Birman–Murakami–Wenzl type over the complex numbers is *symmetric* for a
positive weight `w` on its index type when its parameters and charges are positive real
numbers, its braiding, cup and cap have real entries, the braiding is self-adjoint for the
weights `w c * w e` on the tensor square, and the cap is the cup with its indices lowered by
the weights. For such a datum the braiding operators and the cup–cap operators on the tensor
powers are self-adjoint for the positive definite Hermitian form in which the tensor basis is
orthogonal and a basis tensor has the product of the weights of its letters as its square norm.

* `CatLib.BMW.Datum.IsSymmetric`: the property;
* `CatLib.BMW.Datum.IsSymmetric.extend`, `CatLib.BMW.Datum.IsSymmetric.iter`: it passes to the one-step
  extension, the new lowest index getting the weight `a q` and the new highest the weight `1`,
  and hence to the iterated extensions;
* `CatLib.BMW.Datum.exists_isSymmetric_unit_iter`: the iterated extensions of the trivial datum with a
  positive real parameter, the data of the vector representations of the odd orthogonal
  quantum groups, are symmetric;
* `CatLib.BMW.Datum.IsSymmetric.matX_symm`: the self-adjointness of the matrix of the braiding.
-/

namespace CatLib.BMW

namespace Datum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A braiding datum over the complex numbers is symmetric for a weight `w` on its index type
when its parameters `q`, `a` and its charges are positive real numbers, the weights are
positive, the entries of the braiding, of the cup and of the cap are real, the braiding is
self-adjoint for the form on the tensor square with the weights `w c * w e`, and the cap is
the cup with the indices lowered by the weights. -/
structure IsSymmetric (d : Datum ℂ ℂ ι) (w : ι → ℝ) : Prop where
  /-- The quantum parameter is a positive real number. -/
  q_pos : ∃ r : ℝ, 0 < r ∧ d.q = (r : ℂ)
  /-- The twist parameter is a positive real number. -/
  a_pos : ∃ r : ℝ, 0 < r ∧ d.a = (r : ℂ)
  /-- The weights are positive. -/
  w_pos : ∀ i, 0 < w i
  /-- The charges are positive real numbers. -/
  μ_pos : ∀ i, ∃ r : ℝ, 0 < r ∧ d.μ i = (r : ℂ)
  /-- The entries of the braiding are real. -/
  conj_X : ∀ c e a b, starRingEnd ℂ (d.X c e a b) = d.X c e a b
  /-- The entries of the cup are real. -/
  conj_C : ∀ i j, starRingEnd ℂ (d.C i j) = d.C i j
  /-- The entries of the cap are real. -/
  conj_D : ∀ i j, starRingEnd ℂ (d.D i j) = d.D i j
  /-- The braiding is self-adjoint for the weights. -/
  X_symm : ∀ c e a b,
    ((w c * w e : ℝ) : ℂ) * d.X c e a b = ((w a * w b : ℝ) : ℂ) * d.X a b c e
  /-- The cap is the cup with its indices lowered by the weights. -/
  C_eq : ∀ i j, ((w i * w j : ℝ) : ℂ) * d.C i j = d.D i j

/-- The weight on the index type of the one-step extension: the new lowest index has the weight
`a q`, the new highest index the weight `1`. -/
noncomputable def extWeight (d : Datum ℂ ℂ ι) (w : ι → ℝ) : Ext3 ι → ℝ
  | Ext3.lo => (d.a * d.q).re
  | Ext3.mid i => w i
  | Ext3.hi => 1

open Ext3 in
/-- The one-step extension of a symmetric datum is symmetric. -/
theorem IsSymmetric.extend {d : Datum ℂ ℂ ι} {w : ι → ℝ} (h : d.IsSymmetric w) :
    d.extend.IsSymmetric (extWeight d w) := by
  obtain ⟨q, hq, hdq⟩ := h.q_pos
  obtain ⟨a, ha, hda⟩ := h.a_pos
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hlo : extWeight d w lo = a * q := by
    simp [extWeight, hdq, hda]
  have hmid : ∀ i, extWeight d w (mid i) = w i := fun _ => rfl
  have hhi : extWeight d w hi = 1 := rfl
  refine ⟨⟨q, hq, hdq⟩, ⟨a * q ^ 2, by positivity, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change d.a * d.q ^ 2 = _
    rw [hdq, hda]
    push_cast
    ring
  · rintro (_ | i | _)
    · rw [hlo]
      positivity
    · exact h.w_pos i
    · rw [hhi]
      exact one_pos
  · rintro (_ | i | _)
    · refine ⟨(a * q)⁻¹, by positivity, ?_⟩
      change (d.a * d.q)⁻¹ = _
      rw [hdq, hda]
      push_cast
      ring
    · exact h.μ_pos i
    · refine ⟨a * q, by positivity, ?_⟩
      change d.a * d.q = _
      rw [hdq, hda]
      push_cast
      ring
  · intro c e a' b
    change starRingEnd ℂ (extX d c e a' b) = extX d c e a' b
    rcases c with _ | c | _ <;> rcases e with _ | e | _ <;> rcases a' with _ | a' | _ <;>
      rcases b with _ | b | _ <;>
      simp [extX, hdq, hda, h.conj_X, h.conj_C, h.conj_D, apply_ite (starRingEnd ℂ)]
  · intro i j
    change starRingEnd ℂ (extC d i j) = extC d i j
    rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
      simp [extC, hdq, hda, h.conj_C]
  · intro i j
    change starRingEnd ℂ (extD d i j) = extD d i j
    rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
      simp [extD, hdq, hda, h.conj_D]
  · intro c e a' b
    change _ * extX d c e a' b = _ * extX d a' b c e
    rcases c with _ | c | _ <;> rcases e with _ | e | _ <;> rcases a' with _ | a' | _ <;>
      rcases b with _ | b | _ <;>
      first
      | exact h.X_symm _ _ _ _
      | simp only [hlo, hmid, hhi, extX, Complex.ofReal_mul, Complex.ofReal_one, smul_eq_mul]
    all_goals first
      | simp only [mul_zero]
      | (split_ifs with h1 h2 <;>
          first
          | (subst h1; ring1)
          | (exact absurd h1.symm h2)
          | (exfalso; apply h1; symm; assumption)
          | (simp only [mul_zero]))
      | ring1
      | (rw [← h.C_eq, hdq, hda]; push_cast; field_simp)
  · intro i j
    change _ * extC d i j = extD d i j
    rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
      simp only [hlo, hmid, hhi, extC, extD, smul_eq_mul]
    all_goals first
      | exact h.C_eq _ _
      | simp only [mul_zero]
      | (rw [hdq, hda]; push_cast; field_simp)

/-- The weight on the index type of the iterated extension of a datum with the weight `w`. -/
noncomputable def iterWeight (d : Datum ℂ ℂ ι) (w : ι → ℝ) : ∀ m, Idx ι m → ℝ
  | 0 => w
  | m + 1 => extWeight (d.iter m) (iterWeight d w m)

/-- The iterated extensions of a symmetric datum are symmetric. -/
theorem IsSymmetric.iter {d : Datum ℂ ℂ ι} {w : ι → ℝ} (h : d.IsSymmetric w) :
    ∀ m, (d.iter m).IsSymmetric (iterWeight d w m)
  | 0 => h
  | m + 1 => (IsSymmetric.iter h m).extend

/-- The trivial datum on a one-element index type with a positive real parameter is symmetric
for the weight `1`. -/
theorem unit_isSymmetric (q : ℝ) (hq : 0 < q) (hqC : (q : ℂ) ≠ 0)
    (hzC : (q : ℂ) ^ 2 - 1 ≠ 0) : (Datum.unit ℂ ℂ (q : ℂ) hqC hzC).IsSymmetric fun _ => 1 where
  q_pos := ⟨q, hq, rfl⟩
  a_pos := ⟨1, one_pos, Complex.ofReal_one.symm⟩
  w_pos _ := one_pos
  μ_pos _ := ⟨1, one_pos, Complex.ofReal_one.symm⟩
  conj_X _ _ _ _ := map_one _
  conj_C _ _ := map_one _
  conj_D _ _ := map_one _
  X_symm _ _ _ _ := rfl
  C_eq _ _ := by
    change ((1 * 1 : ℝ) : ℂ) * 1 = 1
    push_cast
    ring

/-- The iterated extensions of the trivial datum with a positive real parameter are symmetric
for some weight. -/
theorem exists_isSymmetric_unit_iter (q : ℝ) (hq : 0 < q) (hqC : (q : ℂ) ≠ 0)
    (hzC : (q : ℂ) ^ 2 - 1 ≠ 0) (m : ℕ) :
    ∃ w : Idx Unit m → ℝ, ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).IsSymmetric w :=
  ⟨_, (unit_isSymmetric q hq hqC hzC).iter m⟩

variable {d : Datum ℂ ℂ ι} {w : ι → ℝ}

/-- The matrix of the braiding of a symmetric datum is self-adjoint for the weights
`w c * w e` on the pairs of indices. -/
theorem IsSymmetric.matX_symm (h : d.IsSymmetric w) (c e a b : ι) :
    ((w c * w e : ℝ) : ℂ) * d.matX (c, e) (a, b) =
      ((w a * w b : ℝ) : ℂ) * starRingEnd ℂ (d.matX (a, b) (c, e)) := by
  change _ * d.X c e a b = _ * starRingEnd ℂ (d.X a b c e)
  rw [h.conj_X, h.X_symm]

end Datum

end CatLib.BMW
