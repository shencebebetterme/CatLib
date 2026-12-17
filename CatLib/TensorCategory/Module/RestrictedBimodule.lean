/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:20:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCategory
public import CatLib.TensorCategory.Module.RestrictionMonoidal

/-! # Restriction of the left action on a bimodule category

The old right action is unchanged. Its interchange with a restricted
left translation by X is the old interchange with translation by F(X).
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (F : A ⥤ B) [F.Monoidal] (D M : Type*) [Category* D] [Category* M]
    [MonoidalCategory D] [MonoidalLeftAction B M] [MonoidalRightAction D M]
    [b : BimoduleCategory B D M]

/-- Restrict only the left action of a bimodule category. -/
@[instance_reducible] def bimodule :
    letI := action F M
    BimoduleCategory A D M := by
  letI := action F M
  exact { translation Y := (restrict F (b.rightTranslations.obj Y)).linear
          naturality g X m := b.naturality g (F.obj X) m
          tensor X m Y Z := b.tensor (F.obj X) m Y Z
          unit X m := b.unit (F.obj X) m }

end CatLib.RestrictAction
