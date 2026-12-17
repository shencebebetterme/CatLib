/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:16:22 +08:00
-/
module

public import CatLib.FusionCategory.Center.IntrinsicDimensionSquare
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.FusionCategory.Witt.Galois
public import CatLib.FusionCategory.Witt.PivotalCharge

/-! # Galois signs of square roots of categorical dimensions

If `[X] = [Y]`, write `X ⊠ Yʳᵉᵛ ≃ Z(B)`. Then the product of the two positive
square roots is `dim(B)`. This identification is preserved under conjugation,
even when `B` has no pivot. Consequently a field automorphism preserves the
positive choice for `X` whenever it does so for `Y`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Model ℂ}

/-- The positive square root of the categorical dimension, as a complex number. -/
def Model.dimRoot (X : Model ℂ) : ℂ :=
  Real.sqrt (categoricalDimOfIso ℂ (fun i : SimpleClass X.C => drinfeldIso i.rep)).re

/-- Any family of bidual comparisons computes the same square root. -/
theorem Model.dimRoot_eq (X : Model ℂ)
    (s : ∀ i : SimpleClass X.C, i.rep ≅ (doubleDual X.C).obj i.rep) :
    X.dimRoot = (Real.sqrt (categoricalDimOfIso ℂ s).re : ℂ) := by
  unfold dimRoot
  rw [categoricalDimOfIso_independent ℂ _ s]

theorem Model.dimRoot_ne_zero (X : Model ℂ) : X.dimRoot ≠ 0 := by
  let s := fun i : SimpleClass X.C => drinfeldIso i.rep
  obtain ⟨x, hx, ex⟩ := categoricalDimOfIso_positive_real s
  rw [X.dimRoot_eq s, ex, Complex.ofReal_re]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hx).ne'

@[simp] theorem dimRoot_reverse (X : Model ℂ) : X.reverse.dimRoot = X.dimRoot :=
  X.reverse.dimRoot_eq (fun i : SimpleClass X.C => drinfeldIso i.rep)

/-- A linear braided equivalence preserves the positive root. -/
theorem dimRoot_equivalence (e : LinearBraidedEquivalence ℂ X.C Y.C) :
    X.dimRoot = Y.dimRoot := by
  unfold Model.dimRoot
  rw [categoricalDimOfIso_equivalence ℂ _ (fun i : SimpleClass Y.C => drinfeldIso i.rep) e.equiv]

/-- The positive root of a product is the product of the positive roots. -/
theorem Product.dimRoot_mul (w : Product X Y Z) : Z.dimRoot = X.dimRoot * Y.dimRoot := by
  let a := fun i : SimpleClass X.C => drinfeldIso i.rep
  let b := fun i : SimpleClass Y.C => drinfeldIso i.rep
  obtain ⟨x, hx, ex⟩ := categoricalDimOfIso_positive_real a
  obtain ⟨y, _, ey⟩ := categoricalDimOfIso_positive_real b
  unfold Model.dimRoot
  rw [w.categoricalDimOfIso_mul a b, ex, ey, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.ofReal_re, Complex.ofReal_re, Real.sqrt_mul hx.le, Complex.ofReal_mul]

/-- Even without a pivot, the positive root for the Drinfeld center of `C`
is the categorical dimension of `C`. -/
theorem dimRoot_center (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (center ℂ C).dimRoot = categoricalDimOfIso ℂ s := by
  let := FusionCategory.center ℂ C
  obtain ⟨x, hx, ex⟩ := categoricalDimOfIso_positive_real s
  unfold Model.dimRoot
  rw [center_dimension_square (k := ℂ) s, ex, ← Complex.ofReal_pow,
    Complex.ofReal_re, Real.sqrt_sq hx.le]

variable (σ : ℂ ≃+* ℂ)

/-- Conjugation always preserves the sign of the center's square root. -/
theorem dimRoot_conjugate_center (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] :
    ((center ℂ C).conjugate σ).dimRoot = σ (center ℂ C).dimRoot := by
  let := SimpleClass.fintype ℂ C
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [dimRoot_center C s]
  let e := conjugateCenter σ C
  have h := conjugate_categoricalDim σ s
  let := FusionCategory.conjugate (C := C) σ
  exact (dimRoot_equivalence (Y := center ℂ C) e).trans ((dimRoot_center C s).trans h)

/-- The product of positive roots for Witt-equivalent categories has
positive Galois conjugates. -/
theorem dimRoot_conjugate_mul (h : classOf X = classOf Y) :
    (X.conjugate σ).dimRoot * (Y.conjugate σ).dimRoot = σ (X.dimRoot * Y.dimRoot) := by
  obtain ⟨B, c, f, ⟨w⟩⟩ := (class_eq_iff_commonCenter X Y).mp h
  have h' := (w.conjugate σ).dimRoot_mul
  change ((center ℂ B).conjugate σ).dimRoot =
    (X.conjugate σ).dimRoot * (Y.conjugate σ).reverse.dimRoot at h'
  rw [dimRoot_reverse, dimRoot_conjugate_center, w.dimRoot_mul, dimRoot_reverse] at h'
  exact h'.symm

/-- Equality of Witt classes transports preservation of the positive
square root by a given field automorphism. -/
theorem dimRoot_conjugate_of_class_eq (h : classOf X = classOf Y)
    (hy : (Y.conjugate σ).dimRoot = σ Y.dimRoot) :
    (X.conjugate σ).dimRoot = σ X.dimRoot := by
  have e := dimRoot_conjugate_mul σ h
  rw [map_mul, ← hy] at e
  exact mul_right_cancel₀ (Y.conjugate σ).dimRoot_ne_zero e

/-- The positive root `n` of a dimension `n²` is fixed under all automorphisms. -/
theorem dimRoot_conjugate_of_nat_sq (X : Model ℂ)
    (s : ∀ i : SimpleClass X.C, i.rep ≅ (doubleDual X.C).obj i.rep)
    (n : ℕ) (h : categoricalDimOfIso ℂ s = (n : ℂ) ^ 2) :
    (X.conjugate σ).dimRoot = σ X.dimRoot := by
  have e : (X.conjugate σ).dimRoot =
      (Real.sqrt (σ (categoricalDimOfIso ℂ s)).re : ℂ) := by
    rw [(X.conjugate σ).dimRoot_eq s]
    exact congrArg (fun z : ℂ => (Real.sqrt z.re : ℂ)) (conjugate_categoricalDim σ s)
  rw [e, X.dimRoot_eq s, h, map_pow, map_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (Nat.cast_nonneg _),
    Complex.ofReal_natCast, map_natCast]

end CatLib.Witt
