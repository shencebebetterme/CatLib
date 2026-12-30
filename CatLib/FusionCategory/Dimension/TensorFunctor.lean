/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:51:19 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Perron dimensions of objects with a common tensor-functor image -/

@[expose] public section
namespace CatLib
open CategoryTheory

/-- Additive monoidal functors preserve dimensions over arbitrary fields. -/
theorem fusionFPDim_monoidal_between (k l : Type*) [Field k] [Field l] {C D : Type*}
    [Category* C] [FusionCategory k C] [Category* D] [FusionCategory l D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] (X : C) :
    fusionFPDim l (F.obj X) = fusionFPDim k X :=
  fusionFPDim_map_between k l F (fun A B => (Functor.Monoidal.μIso F A B).symm)
    (Functor.Monoidal.εIso F).symm X

variable (k : Type*) [Field k] {C D B : Type*}
    [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]
    [Category* B] [FusionCategory k B]

theorem fusionFPDim_monoidal (F : C ⥤ D) [F.Additive] [F.Monoidal] (X : C) :
    fusionFPDim k (F.obj X) = fusionFPDim k X :=
  fusionFPDim_monoidal_between k k F X

theorem fusionFPDim_eq_of_common_image (F : C ⥤ B) [F.Additive] [F.Monoidal]
    (G : D ⥤ B) [G.Additive] [G.Monoidal] {X : C} {Y : D} (e : F.obj X ≅ G.obj Y) :
    fusionFPDim k X = fusionFPDim k Y := by
  rw [← fusionFPDim_monoidal k F X,fusionFPDim_iso k e,fusionFPDim_monoidal]

end CatLib
