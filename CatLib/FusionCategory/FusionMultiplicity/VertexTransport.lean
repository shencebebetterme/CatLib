/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:32:27 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Transport of trivalent morphisms by monoidal functors

A choice of isomorphisms `F(X) ≅ X'` identifies the two compositions of
transported trivalent morphisms with the transports of the two binary trees.
Only the oplax structure is needed for these identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Recoupling
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) {X Y Z W P : C} {X' Y' Z' W' P' : D}

section Oplax
variable [F.OplaxMonoidal] (iX : F.obj X ≅ X') (iY : F.obj Y ≅ Y') (iZ : F.obj Z ≅ Z')
    (iW : F.obj W ≅ W') (iP : F.obj P ≅ P')

/-- Transport a vertex `W ⟶ X ⊗ Y` via the cotensorator of `F`. -/
def mapVertex (v : W ⟶ X ⊗ Y) : W' ⟶ X' ⊗ Y' :=
  iW.inv ≫ F.map v ≫ δ F X Y ≫ (iX.hom ⊗ₘ iY.hom)

/-- Transport a tree with target `X ⊗ (Y ⊗ Z)` using two cotensorators. -/
def mapTree (v : W ⟶ X ⊗ (Y ⊗ Z)) : W' ⟶ X' ⊗ (Y' ⊗ Z') :=
  iW.inv ≫ F.map v ≫ δ F X (Y ⊗ Z) ≫ F.obj X ◁ δ F Y Z ≫
    (iX.hom ⊗ₘ (iY.hom ⊗ₘ iZ.hom))

/-- The intermediate isomorphism cancels on the left tree, and the
associator is carried to the target associator. -/
theorem mapTree_left (w : W ⟶ P ⊗ Z) (v : P ⟶ X ⊗ Y) :
    mapTree F iX iY iZ iW (w ≫ v ▷ Z ≫ (α_ X Y Z).hom) =
      mapVertex F iP iZ iW w ≫ mapVertex F iX iY iP v ▷ Z' ≫ (α_ X' Y' Z').hom := by
  simp only [mapVertex, mapTree, Category.assoc, Functor.map_comp,
    tensorHom_comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerRight_comp_tensorHom_assoc, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality, δ_natural_left_assoc, Functor.OplaxMonoidal.associativity_assoc]

/-- The intermediate isomorphism cancels on the right tree. -/
theorem mapTree_right (w : W ⟶ X ⊗ P) (v : P ⟶ Y ⊗ Z) :
    mapTree F iX iY iZ iW (w ≫ X ◁ v) =
      mapVertex F iX iP iW w ≫ X' ◁ mapVertex F iY iZ iP v := by
  simp only [mapVertex, mapTree, Category.assoc, Functor.map_comp,
    tensorHom_comp_whiskerLeft, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_tensorHom, ← whiskerLeft_comp_tensorHom, δ_natural_right_assoc]

/-- A linear functor preserves the coefficients in a tree expansion. -/
theorem mapTree_sum {k : Type*} [Semiring k] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] [F.Additive] [F.Linear k] {I : Type*} [Fintype I]
    (s : I → k) (v : I → (W ⟶ X ⊗ (Y ⊗ Z))) :
    mapTree F iX iY iZ iW (∑ j, s j • v j) =
      ∑ j, s j • mapTree F iX iY iZ iW (v j) := by
  simp only [mapTree, Functor.map_sum, Functor.map_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

end Oplax

/-- Faithful strong monoidal functors preserve nonzero vertices. -/
theorem mapVertex_ne_zero [F.Monoidal] [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D]
    [F.PreservesZeroMorphisms] [F.Faithful] (iX : F.obj X ≅ X') (iY : F.obj Y ≅ Y')
    (iW : F.obj W ≅ W') {v : W ⟶ X ⊗ Y} (hv : v ≠ 0) :
    mapVertex F iX iY iW v ≠ 0 := by
  simpa only [mapVertex, ne_eq, Limits.comp_eq_zero_iff_of_epi, Limits.comp_eq_zero_iff_of_mono,
    Functor.map_eq_zero_iff] using hv

end CatLib.Recoupling
