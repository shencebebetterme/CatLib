/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:25:37 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Deligne.Pairs
public import CatLib.CategoryTheory.Dagger.Polar.DirectSum

/-! # Orthogonal simple decompositions and a matrix realization -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CStarCategory
/-- An orthogonal decomposition of every object over a fixed family of mutually
orthogonal scalar objects. The chosen family need not be small. -/
structure DaggerFrame {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
    {I : Type*} (S : I → C) where
  scalar (i : I) : (S i ⟶ S i) ≃ₗ[ℂ] ℂ
  restore (i : I) (f : S i ⟶ S i) : scalar i f • 𝟙 _ = f
  disjoint {i j : I} : i ≠ j → ∀ f : S i ⟶ S j, f = 0
  index : C → Type
  [finite : ∀ X, Fintype (index X)]
  label (X : C) : index X → I
  parts (X : C) : Resolution (S ∘ label X) X
  adjoint (X : C) (i : index X) : dagger ((parts X).proj i) = (parts X).incl i

attribute [instance] DaggerFrame.finite

open scoped Classical Matrix
namespace DaggerFrame
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
variable {I : Type*} {S : I → C} (A : DaggerFrame S)

variable {i j k : I}
open Limits

def coeff (i j : I) : (S i ⟶ S j) →ₗ[ℂ] ℂ :=
  if h : i = j then h ▸ (A.scalar i).toLinearMap else 0

@[simp] theorem diag (f : S i ⟶ S i) : A.coeff i i f = A.scalar i f := by
  simp [coeff]

@[simp] theorem scalar_id (i : I) : A.scalar i (𝟙 _) = 1 := by
  have t := A.restore i ((A.scalar i).symm 1)
  rw [LinearEquiv.apply_symm_apply,one_smul] at t
  rw [t,LinearEquiv.apply_symm_apply]

theorem injective (i j : I) : Function.Injective (A.coeff i j) := by
  by_cases h : i = j
  · subst j
    intro f g w
    exact (A.scalar i).injective (by simpa using w)
  exact fun f g _ => (A.disjoint h f).trans (A.disjoint h g).symm

theorem mul (f : S i ⟶ S j) (g : S j ⟶ S k) :
    A.coeff i k (f ≫ g) = A.coeff j k g * A.coeff i j f := by
  by_cases h : i = j
  · subst j
    conv_lhs => rw [← A.restore i f]
    simp [Linear.smul_comp,mul_comm]
  simp [A.disjoint h f]

variable [DaggerLinear C]

theorem star_coeff (f : S i ⟶ S j) :
    A.coeff j i (dagger f) = star (A.coeff i j f) := by
  by_cases h : i = j
  · subst j
    conv_lhs => rw [← A.restore i f]
    simp [DaggerLinear.smul]
  rw [A.disjoint h f,A.disjoint (Ne.symm h) (dagger 0),map_zero,map_zero,star_zero]

variable {X Y Z : C}

def matrix (f : X ⟶ Y) : Matrix (A.index Y) (A.index X) ℂ :=
  Matrix.of fun i j => A.coeff (A.label X j) (A.label Y i)
    ((A.parts X).incl j ≫ f ≫ (A.parts Y).proj i)

omit [DaggerLinear C] in
theorem matrix_id (X : C) : A.matrix (𝟙 X) = 1 := by
  ext i j
  simp only [matrix,Matrix.of_apply,Category.id_comp]
  by_cases h : j = i
  · subst j
    simp [(A.parts X).self]
  rw [(A.parts X).other h,map_zero,Matrix.one_apply_ne (Ne.symm h)]

omit [DaggerLinear C] in
theorem matrix_comp (f : X ⟶ Y) (g : Y ⟶ Z) : A.matrix (f ≫ g) = A.matrix g * A.matrix f := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [matrix,Matrix.of_apply,← A.mul,← map_sum,Category.assoc,← Preadditive.comp_sum]
  simp only [← Category.assoc ((A.parts Y).proj _),← Preadditive.sum_comp,(A.parts Y).total,
    Category.id_comp]

theorem matrix_dagger (f : X ⟶ Y) : A.matrix (dagger f) = (A.matrix f)ᴴ := by
  ext i j
  simp only [matrix,Matrix.of_apply,Matrix.conjTranspose_apply,← A.star_coeff,
    DaggerCategory.dagger_comp,← A.adjoint,DaggerCategory.dagger_dagger,Category.assoc]

end DaggerFrame
end CatLib
