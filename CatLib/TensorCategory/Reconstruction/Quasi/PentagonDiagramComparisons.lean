/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:28:33 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.PentagonComparisons

/-! # The five vertices of the transported pentagon

At each vertex the two adjoining edges give comparisons to the same
parenthesized product in the source. These comparisons agree by
naturality and the pentagon in the category of vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory MonoidalCategory

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)
    (W X Y Z : C)

set_option backward.isDefEq.respectTransparency false

namespace Pentagon

/-- The left side of (5.20) with the same source as the right side. -/
def leftPath (X Y Z : C) :
    F.obj X ⊗ (F.obj Y ⊗ F.obj Z) ≅ F.obj ((X ⊗ Y) ⊗ Z) :=
  (α_ (F.obj X) (F.obj Y) (F.obj Z)).symm ≪≫ quasiLeftTriple k F J X Y Z

@[reassoc]
theorem compare (X Y Z : C) :
    (quasiAssociatorIso k F J X Y Z).hom ≫ (quasiRightTriple k F J X Y Z).hom =
    (leftPath k F J X Y Z).hom ≫ F.map (α_ X Y Z).hom := by
  rw [quasiAssociatorIso_compare, leftPath, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- The vertex `(((W X) Y) Z)`. -/
@[reassoc]
theorem first_left :
    (firstComparison k F J W X Y Z).hom ≫ (leftPath k F J (W ⊗ X) Y Z).hom =
    (appendComparison k F W X Y Z).hom ≫ (leftPath k F J W X Y).hom ▷ F.obj Z ≫
      (J.tensorIso.app ((W ⊗ X) ⊗ Y, Z)).hom := by
  simp only [firstComparison, appendComparison, leftPath, quasiLeftTriple,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, Category.assoc]
  have h := associator_inv_naturality_left (X := F.obj W ⊗ F.obj X) (X' := F.obj (W ⊗ X))
    (J.tensorIso.app (W, X)).hom (F.obj Y) (F.obj Z)
  rw [reassoc_of% h, pentagon_inv_assoc]

/-- The vertex `((W X) (Y Z))`. -/
@[reassoc]
theorem last_left :
    (lastComparison k F J W X Y Z).hom ≫ (leftPath k F J W X (Y ⊗ Z)).hom =
    (firstComparison k F J W X Y Z).hom ≫ (quasiRightTriple k F J (W ⊗ X) Y Z).hom := by
  simp only [lastComparison, firstComparison, leftPath, quasiLeftTriple, quasiRightTriple,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rfl

/-- The vertex `((W (X Y)) Z)`. -/
@[reassoc]
theorem middle_left :
    (middleComparison k F J W X Y Z).hom ≫ (leftPath k F J W (X ⊗ Y) Z).hom =
    (appendComparison k F W X Y Z).hom ≫ (quasiRightTriple k F J W X Y).hom ▷ F.obj Z ≫
      (J.tensorIso.app (W ⊗ (X ⊗ Y), Z)).hom := by
  simp only [middleComparison, appendComparison, leftPath, quasiLeftTriple, quasiRightTriple,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  have t := associator_inv_naturality_middle (F.obj W) (Y := F.obj X ⊗ F.obj Y)
    (Y' := F.obj (X ⊗ Y)) (J.tensorIso.app (X, Y)).hom (F.obj Z)
  rw [reassoc_of% t]

/-- The vertex `(W ((X Y) Z))`. -/
@[reassoc]
theorem middle_right :
    (middleComparison k F J W X Y Z).hom ≫ (quasiRightTriple k F J W (X ⊗ Y) Z).hom =
    F.obj W ◁ (leftPath k F J X Y Z).hom ≫ (J.tensorIso.app (W, (X ⊗ Y) ⊗ Z)).hom := by
  simp only [middleComparison, leftPath, quasiLeftTriple, quasiRightTriple,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeft_comp, Category.assoc]

/-- The vertex `(W (X (Y Z)))`. -/
@[reassoc]
theorem last_right :
    (lastComparison k F J W X Y Z).hom ≫ (quasiRightTriple k F J W X (Y ⊗ Z)).hom =
    F.obj W ◁ (quasiRightTriple k F J X Y Z).hom ≫
      (J.tensorIso.app (W, X ⊗ (Y ⊗ Z))).hom := by
  simp only [lastComparison, quasiRightTriple, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerLeft_comp, Category.assoc]

end Pentagon
end CatLib.FiberEnd
