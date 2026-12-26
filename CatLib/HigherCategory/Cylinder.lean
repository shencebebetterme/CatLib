/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.ContractibleDiagonal
public import CatLib.HigherCategory.HomotopyPullback.Laws
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section
/-! # The cylinder on a simplicial set -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

/-- The deformation of the cylinder on `X` onto its end `1`: at time `t` it sends `(x, s)` to
`(x, max s t)`. -/
noncomputable def cylinderDeformation (X : SSet.{u}) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalMax)

/-- At time `0` the deformation of the cylinder is the identity. -/
theorem ι₀_cylinderDeformation (X : SSet.{u}) :
    SSet.ι₀ ≫ cylinderDeformation X = 𝟙 (X ⊗ Δ[1]) := by
  have h : (SSet.ι₀ : X ⊗ Δ[1] ⟶ _) ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
      snd X Δ[1] ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    ext : 1 <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylinderDeformation]
  · rw [cylinderDeformation, Category.assoc, lift_snd, reassoc_of% h,
      lift_id_const_zero_intervalMax, Category.comp_id, Category.id_comp]

/-- At time `1` the deformation of the cylinder is the projection to `X` followed by the
inclusion of the end `1`. -/
theorem ι₁_cylinderDeformation (X : SSet.{u}) :
    SSet.ι₁ ≫ cylinderDeformation X = fst X Δ[1] ≫ SSet.ι₁ := by
  have h : (SSet.ι₁ : X ⊗ Δ[1] ⟶ _) ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
      snd X Δ[1] ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
    ext : 1 <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylinderDeformation]
  · rw [cylinderDeformation, Category.assoc, lift_snd, reassoc_of% h,
      lift_id_const_one_intervalMax, Category.assoc, SSet.ι₁_snd]
    rfl

/-- The inclusion of a simplicial set at the end `1` of its cylinder is a weak homotopy
equivalence: the projection is a homotopy inverse. -/
theorem isWeakEquivalence_ι₁ (X : SSet.{u}) :
    IsWeakEquivalence (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) :=
  isWeakEquivalence_of_homotopyInverse _ (fst X Δ[1]) (by rw [SSet.ι₁_fst])
    (HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds (cylinderDeformation X)
      (ι₀_cylinderDeformation X) (ι₁_cylinderDeformation X))).symm

end HigherCat
