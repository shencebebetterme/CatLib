/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:30:23 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.PentagonDiagramComparisons

/-! # The pentagon for a quasi-fiber associator

Both paths in (5.22) act on the same right-associated object. Postcompose
with the comparison into `F(W ⊗ (X ⊗ (Y ⊗ Z)))`. The comparison maps at
internal vertices cancel, leaving exactly the two paths in the pentagon of
the source category, mapped by `F`.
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

/-- Move the associator on the last three factors through the final comparison. -/
@[reassoc]
theorem last_three :
    F.obj W ◁ (quasiAssociatorIso k F J X Y Z).hom ≫
      (lastComparison k F J W X Y Z).hom ≫ (quasiRightTriple k F J W X (Y ⊗ Z)).hom =
    (middleComparison k F J W X Y Z).hom ≫ (quasiRightTriple k F J W (X ⊗ Y) Z).hom ≫
      F.map (W ◁ (α_ X Y Z).hom) := by
  have h := quasiTensorIso_naturality k F J (𝟙 W) (α_ X Y Z).hom
  simp only [F.map_id, id_tensorHom] at h
  rw [last_right, ← whiskerLeft_comp_assoc, compare, whiskerLeft_comp_assoc,
    middle_right_assoc, h]

/-- Move the associator on the first three factors through the initial comparison. -/
@[reassoc]
theorem first_three :
    (quasiAssociatorIso k F J W X Y).hom ▷ F.obj Z ≫
      (quasiRightTriple k F J W X Y).hom ▷ F.obj Z ≫
        (J.tensorIso.app (W ⊗ (X ⊗ Y), Z)).hom =
    (leftPath k F J W X Y).hom ▷ F.obj Z ≫ (J.tensorIso.app ((W ⊗ X) ⊗ Y, Z)).hom ≫
      F.map ((α_ W X Y).hom ▷ Z) := by
  have h := quasiTensorIso_naturality k F J (α_ W X Y).hom (𝟙 Z)
  simp only [F.map_id, tensorHom_id] at h
  rw [← comp_whiskerRight_assoc, compare, comp_whiskerRight_assoc, h]

end Pentagon
open Pentagon

/-- EGNO (5.22), as an equality of maps on the right-associated fourfold fiber.
No coherence axiom for the quasi-fiber comparison is required. -/
theorem quasiAssociatorIso_pentagon :
    ((firstComparison k F J W X Y Z).hom ≫ (quasiAssociatorIso k F J (W ⊗ X) Y Z).hom ≫
        (firstComparison k F J W X Y Z).inv) ≫
      ((lastComparison k F J W X Y Z).hom ≫ (quasiAssociatorIso k F J W X (Y ⊗ Z)).hom ≫
        (lastComparison k F J W X Y Z).inv) =
    ((appendComparison k F W X Y Z).hom ≫ (quasiAssociatorIso k F J W X Y).hom ▷ F.obj Z ≫
        (appendComparison k F W X Y Z).inv) ≫
      ((middleComparison k F J W X Y Z).hom ≫ (quasiAssociatorIso k F J W (X ⊗ Y) Z).hom ≫
        (middleComparison k F J W X Y Z).inv) ≫
      (F.obj W ◁ (quasiAssociatorIso k F J X Y Z).hom) := by
  apply (cancel_mono ((lastComparison k F J W X Y Z).hom ≫
    (quasiRightTriple k F J W X (Y ⊗ Z)).hom)).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [Pentagon.compare, last_left_assoc, Iso.inv_hom_id_assoc, compare_assoc, first_left_assoc,
    last_three, Iso.inv_hom_id_assoc, compare_assoc, middle_left_assoc,
    Iso.inv_hom_id_assoc, first_three_assoc]
  simp only [← F.map_comp, pentagon]

end CatLib.FiberEnd
