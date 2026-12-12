module

public import CatLib.TQFT.LinkingSignature
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Int.Order.Units

/-!
# Linking matrices and the two algebraic Kirby moves

The diagonal entries record component framings and the off-diagonal
entries record pairwise linking numbers. We calculate the effect of
`eᵢ ↦ eᵢ + t eⱼ` and of adjoining a disjoint framed component.
The input here is integral matrix data. Relating this data to a geometric
band sum is a separate step.

See Kirby, *A calculus for framed links in S³*, moves 1 and 2.
-/

@[expose] public section
noncomputable section

namespace CatLib.LinkingMatrix
open Matrix

variable {ι : Type*}

section Slides

variable [DecidableEq ι]

/-- The linking matrix `Aᵢᵢ = fᵢ`, `Aᵢⱼ = lk(i,j)` for `i ≠ j`. -/
def ofFramings (f : ι → ℤ) (lk : ι → ι → ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if i = j then f i else lk i j

@[simp] theorem ofFramings_diag (f : ι → ℤ) (lk : ι → ι → ℤ) (i : ι) :
    ofFramings f lk i i = f i := by simp [ofFramings]

@[simp] theorem ofFramings_off (f : ι → ℤ) (lk : ι → ι → ℤ) {i j : ι} (h : i ≠ j) :
    ofFramings f lk i j = lk i j := by simp [ofFramings, h]

theorem ofFramings_isSymm (f : ι → ℤ) {lk : ι → ι → ℤ}
    (h : ∀ i j, lk i j = lk j i) : (ofFramings f lk).IsSymm := by
  unfold IsSymm
  ext i j
  by_cases hij : i = j
  · subst j
    rfl
  · rw [transpose_apply, ofFramings_off _ _ (Ne.symm hij), ofFramings_off _ _ hij, h]

variable (A : Matrix ι ι ℤ)

/-- Reversing the components with signs `εᵢ = −1` changes an entry
to `εᵢ εⱼ Aᵢⱼ`. Each sign belongs to `ℤˣ = {1, −1}`. -/
def reorient (ε : ι → ℤˣ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => (ε i : ℤ) * (ε j : ℤ) * A i j

omit [DecidableEq ι] in
@[simp] theorem reorient_framing (ε : ι → ℤˣ) (i : ι) :
    reorient A ε i i = A i i := by
  simp [reorient, ← Units.val_mul]

variable [Fintype ι] {i j : ι}

/-- Orientation choices on individual components do not affect `σ(A)`. -/
theorem signature_reorient (ε : ι → ℤˣ) : signature (reorient A ε) = signature A := by
  let P := diagonal fun i => (ε i : ℤ)
  have hP : P * P = 1 := by
    simp [P, diagonal_mul_diagonal, ← Units.val_mul]
  have h : reorient A ε = Pᵀ * A * P := by
    ext a b
    simp [P, reorient, mul_diagonal, diagonal_mul]
    ring
  rw [h, signature_congr A P ⟨⟨P, P, hP, hP⟩, rfl⟩]

/-- The integral basis change `eᵢ ↦ eᵢ + t eⱼ` acts by `A ↦ Pᵀ A P`.
For a single handle slide, `t = ±1` records the relative orientation. -/
def slide (i j : ι) (t : ℤ) : Matrix ι ι ℤ :=
  (transvection j i t)ᵀ * A * transvection j i t

theorem slide_isSymm (hA : A.IsSymm) (i j : ι) (t : ℤ) :
    (slide A i j t).IsSymm := by
  simp only [IsSymm, slide, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

omit [Fintype ι] in
private theorem transvection_transpose (i j : ι) (t : ℤ) :
    (transvection j i t)ᵀ = transvection i j t := by
  simp [transvection]

/-- Entries away from the moving row and column are unchanged. -/
@[simp] theorem slide_off (j : ι) (t : ℤ) {a b : ι} (ha : a ≠ i) (hb : b ≠ i) :
    slide A i j t a b = A a b := by
  simp [slide, transvection_transpose, ha, hb]

/-- The new linking with `b ≠ i` is `Aᵢᵦ + t Aⱼᵦ`. -/
theorem slide_row (j : ι) (t : ℤ) {b : ι} (hb : b ≠ i) :
    slide A i j t i b = A i b + t * A j b := by
  simp [slide, transvection_transpose, hb]

/-- The new framing is `fᵢ + 2 t lk(i,j) + t² fⱼ`. -/
theorem slide_framing (hA : A.IsSymm) (i j : ι) (t : ℤ) :
    slide A i j t i i = A i i + 2 * t * A i j + t ^ 2 * A j j := by
  simp only [slide, transvection_transpose, mul_transvection_apply_same,
    transvection_mul_apply_same, hA.apply i j]
  ring

@[simp] theorem slide_zero (i j : ι) : slide A i j 0 = A := by simp [slide]

/-- Slides of the same component over the same companion add their coefficients. -/
theorem slide_slide (hij : i ≠ j) (s t : ℤ) :
    slide (slide A i j s) i j t = slide A i j (s + t) := by
  unfold slide
  rw [← transvection_mul_transvection_same j i hij.symm, transpose_mul]
  simp only [Matrix.mul_assoc]

@[simp] theorem slide_undo (hij : i ≠ j) (t : ℤ) :
    slide (slide A i j t) i j (-t) = A := by
  rw [slide_slide A hij, add_neg_cancel, slide_zero]

/-- Integral handle slides preserve signature, even for singular linking forms. -/
theorem signature_slide (hij : i ≠ j) (t : ℤ) :
    signature (slide A i j t) = signature A := by
  apply signature_congr
  rw [Matrix.isUnit_iff_isUnit_det, det_transvection_of_ne _ _ hij.symm]
  exact isUnit_one

end Slides

variable (A : Matrix ι ι ℤ)

/-- Adjoin a disjoint component with framing `s` as the last block `[s]`. -/
def stabilize (s : ℤ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ :=
  fromBlocks A 0 0 (diagonal fun _ => s)

@[simp] theorem stabilize_old (s : ℤ) (a b : ι) :
    stabilize A s (.inl a) (.inl b) = A a b := rfl

@[simp] theorem stabilize_new (s : ℤ) :
    stabilize A s (.inr ()) (.inr ()) = s := by simp [stabilize]

@[simp] theorem stabilize_left (s : ℤ) (a : ι) :
    stabilize A s (.inl a) (.inr ()) = 0 := rfl

@[simp] theorem stabilize_right (s : ℤ) (a : ι) :
    stabilize A s (.inr ()) (.inl a) = 0 := rfl

theorem stabilize_isSymm (hA : A.IsSymm) (s : ℤ) : (stabilize A s).IsSymm := by
  simp only [IsSymm, stabilize, fromBlocks_transpose, hA.eq, transpose_zero, diagonal_transpose]

variable [Fintype ι] [DecidableEq ι]

/-- A disjoint `s`-framed component changes signature by `sign(s)`. -/
theorem signature_stabilize (s : ℤ) :
    signature (stabilize A s) = signature A +
      ((if 0 < s then 1 else 0) - (if s < 0 then 1 else 0)) := by
  simp [stabilize, signature_fromBlocks, signature_diagonal]

@[simp] theorem signature_stabilize_zero : signature (stabilize A 0) = signature A := by
  simp [signature_stabilize]

@[simp] theorem signature_stabilize_positive : signature (stabilize A 1) = signature A + 1 := by
  simp [signature_stabilize]

@[simp] theorem signature_stabilize_negative : signature (stabilize A (-1)) = signature A - 1 := by
  simp [signature_stabilize, sub_eq_add_neg]

end CatLib.LinkingMatrix
