/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:34:52 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Fusion and braid matrices from categorical isomorphisms

For a basis of outgoing fusion morphisms, rows label the initial basis and columns the
final basis. Precomposition with the inverse isomorphism extracts the coefficients.
Composition then reads from left to right as matrix multiplication. The two hexagons
hold for arbitrary finite multiplicities and arbitrary choices of the intermediate bases.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Module
namespace CatLib.Recoupling

variable {k C : Type*} [Semiring k] [Category* C] [Preadditive C] [Linear k C]
  {X Y Z D : C} {ι κ ν : Type*}

/-- Entry in row i, column j is the j-coordinate of e.inv ≫ B i in the target basis. -/
def homMatrix (e : X ≅ Y) (B : Basis ι k (X ⟶ D)) (B' : Basis κ k (Y ⟶ D)) :
    Matrix ι κ k := fun i j => B'.repr (e.inv ≫ B i) j

/-- Reconstruct a fusion morphism at the source from one row of coefficients. -/
theorem homMatrix_expansion [Fintype κ] (e : X ≅ Y) (B : Basis ι k (X ⟶ D))
    (B' : Basis κ k (Y ⟶ D)) (i : ι) :
    e.hom ≫ (∑ j, homMatrix e B B' i j • B' j) = B i := by
  simp [homMatrix, B'.sum_repr]

@[simp] theorem homMatrix_refl [DecidableEq ι] (B : Basis ι k (X ⟶ D)) :
    homMatrix (Iso.refl X) B B = 1 := by
  ext i j
  simp [homMatrix, Matrix.one_apply, Finsupp.single_apply]

/-- Intermediate basis coordinates cancel when two transports are composed. -/
theorem homMatrix_trans [Fintype κ] (e : X ≅ Y) (f : Y ≅ Z) (B : Basis ι k (X ⟶ D))
    (B' : Basis κ k (Y ⟶ D)) (B'' : Basis ν k (Z ⟶ D)) :
    homMatrix (e ≪≫ f) B B'' = homMatrix e B B' * homMatrix f B' B'' := by
  ext i j
  change B''.repr ((f.inv ≫ e.inv) ≫ B i) j = _
  rw [Category.assoc, ← B'.sum_repr (e.inv ≫ B i), Preadditive.comp_sum]
  simp [Matrix.mul_apply, homMatrix, Linear.comp_smul, Finsupp.finsetSum_apply]

@[simp] theorem homMatrix_mul_symm [Fintype κ] [DecidableEq ι] (e : X ≅ Y)
    (B : Basis ι k (X ⟶ D)) (B' : Basis κ k (Y ⟶ D)) :
    homMatrix e B B' * homMatrix e.symm B' B = 1 := by
  rw [← homMatrix_trans, Iso.self_symm_id, homMatrix_refl]

section Braided
variable [MonoidalCategory C] [BraidedCategory C]

/-- Multiplicity-indexed braiding coefficients for any bases of the two fusion spaces. -/
abbrev rMatrix (X Y : C) (B : Basis ι k (X ⊗ Y ⟶ D)) (B' : Basis κ k (Y ⊗ X ⟶ D)) :=
  homMatrix (β_ X Y) B B'

/-- The forward braiding hexagon in bases of the six outgoing Hom spaces. -/
theorem homMatrix_hexagon_forward (X Y Z : C) {ι₀ ι₁ ι₂ ι₃ ι₄ ι₅ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₄] [Fintype ι₅]
    (B0 : Basis ι₀ k ((X ⊗ Y) ⊗ Z ⟶ D))
    (B1 : Basis ι₁ k (X ⊗ (Y ⊗ Z) ⟶ D))
    (B2 : Basis ι₂ k ((Y ⊗ Z) ⊗ X ⟶ D))
    (B3 : Basis ι₃ k (Y ⊗ (Z ⊗ X) ⟶ D))
    (B4 : Basis ι₄ k ((Y ⊗ X) ⊗ Z ⟶ D))
    (B5 : Basis ι₅ k (Y ⊗ (X ⊗ Z) ⟶ D)) :
    homMatrix (α_ X Y Z) B0 B1 * (homMatrix (β_ X (Y ⊗ Z)) B1 B2 *
      homMatrix (α_ Y Z X) B2 B3) =
    homMatrix (whiskerRightIso (β_ X Y) Z) B0 B4 * (homMatrix (α_ Y X Z) B4 B5 *
      homMatrix (whiskerLeftIso Y (β_ X Z)) B5 B3) := by
  simp only [← homMatrix_trans, BraidedCategory.hexagon_forward_iso]

/-- The reverse braiding hexagon in bases of the six outgoing Hom spaces. -/
theorem homMatrix_hexagon_reverse (X Y Z : C) {ι₀ ι₁ ι₂ ι₃ ι₄ ι₅ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₄] [Fintype ι₅]
    (B0 : Basis ι₀ k (X ⊗ (Y ⊗ Z) ⟶ D))
    (B1 : Basis ι₁ k ((X ⊗ Y) ⊗ Z ⟶ D))
    (B2 : Basis ι₂ k (Z ⊗ (X ⊗ Y) ⟶ D))
    (B3 : Basis ι₃ k ((Z ⊗ X) ⊗ Y ⟶ D))
    (B4 : Basis ι₄ k (X ⊗ (Z ⊗ Y) ⟶ D))
    (B5 : Basis ι₅ k ((X ⊗ Z) ⊗ Y ⟶ D)) :
    homMatrix ((α_ X Y Z).symm) B0 B1 * (homMatrix (β_ (X ⊗ Y) Z) B1 B2 *
      homMatrix ((α_ Z X Y).symm) B2 B3) =
    homMatrix (whiskerLeftIso X (β_ Y Z)) B0 B4 * (homMatrix ((α_ X Z Y).symm) B4 B5 *
      homMatrix (whiskerRightIso (β_ X Z) Y) B5 B3) := by
  simp only [← homMatrix_trans, BraidedCategory.hexagon_reverse_iso]

end Braided
end CatLib.Recoupling
