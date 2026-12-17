/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:44:14 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.AssociatorIso
public import CatLib.TensorCategory.Reconstruction.Antipode

/-! # Cups and caps of a quasi-fiber functor (EGNO §5.13)

Transport the source evaluation and coevaluation through the tensor and
unit comparisons. These maps are dinatural even though their triangle
identities involve the reconstructed associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [RightRigidCategory C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)

/-- The cap on the fibers as transported by the quasi-tensor comparison. -/
def quasiEvaluation (X : C) : F.obj (Xᘁ) ⊗ F.obj X ⟶ 𝟙_ (ModuleCat.{w} k) :=
  (J.tensorIso.app (Xᘁ, X)).hom ≫ F.map (ε_ X (Xᘁ)) ≫ J.unitIso.inv

/-- The cup on the fibers as transported by the quasi-tensor comparison. -/
def quasiCoevaluation (X : C) : 𝟙_ (ModuleCat.{w} k) ⟶ F.obj X ⊗ F.obj (Xᘁ) :=
  J.unitIso.hom ≫ F.map (η_ X (Xᘁ)) ≫ (J.tensorIso.app (X, Xᘁ)).inv

@[reassoc] theorem quasiEvaluation_naturality {X Y : C} (f : X ⟶ Y) :
    F.map (fᘁ) ▷ F.obj X ≫ quasiEvaluation k F J X =
      F.obj (Yᘁ) ◁ F.map f ≫ quasiEvaluation k F J Y := by
  have l := quasiTensorIso_naturality k F J (fᘁ) (𝟙 X)
  have r := quasiTensorIso_naturality k F J (𝟙 (Yᘁ)) f
  rw [F.map_id, tensorHom_id, tensorHom_id] at l
  rw [F.map_id, id_tensorHom, id_tensorHom] at r
  unfold quasiEvaluation
  rw [← Category.assoc, l, ← Category.assoc (F.obj (Yᘁ) ◁ F.map f), r,
    Category.assoc, Category.assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
    rightAdjointMate_comp_evaluation]

@[reassoc] theorem quasiCoevaluation_naturality {X Y : C} (f : X ⟶ Y) :
    quasiCoevaluation k F J Y ≫ F.obj Y ◁ F.map (fᘁ) =
      quasiCoevaluation k F J X ≫ F.map f ▷ F.obj (Xᘁ) := by
  have l := quasiTensorIso_naturality k F J (𝟙 Y) (fᘁ)
  have r := quasiTensorIso_naturality k F J f (𝟙 (Xᘁ))
  rw [F.map_id, id_tensorHom, id_tensorHom] at l
  rw [F.map_id, tensorHom_id, tensorHom_id] at r
  apply (cancel_mono (J.tensorIso.app (Y, Xᘁ)).hom).mp
  unfold quasiCoevaluation
  rw [Category.assoc, l, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    Category.assoc, r, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← F.map_comp, ← F.map_comp, coevaluation_comp_rightAdjointMate]

end CatLib.FiberEnd
