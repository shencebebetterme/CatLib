/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:46:47 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.DirectSum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Sums of positive endomorphisms in a C*-category -/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  {X : C} {I : Type*} [Fintype I] {p : I → (X ⟶ X)}

/-- A single invertible summand suffices for invertibility of a positive sum. -/
theorem Positive.sum_isIso (h : ∀ i, Positive (p i)) (j : I) [hj : IsIso (p j)] :
    IsIso (∑ i, p i) := by
  let := endAlgebra X
  let := CStarAlgebra.spectralOrder (End X)
  let := CStarAlgebra.spectralOrderedRing (End X)
  have pos (i : I) : 0 ≤ End.of (p i) := by
    obtain ⟨a,ha⟩ := h i
    rw [ha]
    exact star_mul_self_nonneg (End.of a)
  have e : (∑ i, End.of (p i)).asHom = ∑ i, p i := by rw [End.sum_asHom]
  rw [← e]
  have le : End.of (p j) ≤ ∑ i, End.of (p i) :=
    Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ j)
  exact (isUnit_iff_isIso _).mp (CStarAlgebra.isUnit_of_le _ le
    ⟨pos j,(isUnit_iff_isIso _).mpr hj⟩)

/-- The Gram sum of a nonempty finite family of isomorphisms gives an
invertible change of metric, including when the codomains vary. -/
theorem gram_factor [Nonempty I] {Y : I → C} (b : ∀ i, X ≅ Y i) :
    ∃ a : X ≅ X, (∑ i, (b i).hom ≫ dagger (b i).hom) = a.hom ≫ dagger a.hom := by
  have pos (i : I) := positive_square (b i).hom
  let j := Classical.arbitrary I
  let : IsIso ((b j).hom ≫ dagger (b j).hom) := (b j ≪≫ DaggerCategory.daggerIso (b j)).isIso_hom
  let := Positive.sum_isIso pos j
  have h := Positive.sum Finset.univ _ pos
  let := root_iso h
  refine ⟨asIso (root h),?_⟩
  change _ = root h ≫ dagger (root h)
  rw [(root_positive h).adjoint,root_square]

end CatLib.CStarCategory
