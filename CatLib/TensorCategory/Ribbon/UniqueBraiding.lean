/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:22:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.BraidingPullback
public import CatLib.CategoryTheory.Monoidal.Braid.PreservesCrossing
public import CatLib.TensorCategory.Ribbon.UniquePivot

/-! # Fully faithful tensor functors from categories with a unique braiding

Uniqueness on the actual tensor category forces every tensorator to
intertwine crossings. With uniqueness of the pivot as well, it intertwines
the twists of any ribbon structures on the two categories.
-/

@[expose] public section
namespace CatLib
open CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [b : BraidedCategory C] [d : BraidedCategory D]
    [Subsingleton (BraidedCategory C)]

theorem preservesCrossing_of_unique_braiding (F : C ⥤ D)
    [F.Monoidal] [F.Full] [F.Faithful] (X Y : C) : PreservesCrossing F X Y := by
  have p := pullBraiding_map F d X Y
  rw [Subsingleton.elim (pullBraiding F d) b] at p
  simp only [PreservesCrossing,p,Functor.Monoidal.μ_δ_assoc]

theorem RibbonStructure.map_of_unique_choices [RightRigidCategory C] [RightRigidCategory D]
    [Subsingleton (PivotalStructure C)] (r : RibbonStructure C) (s : RibbonStructure D)
    (F : C ⥤ D) [m : F.Monoidal] [F.Full] [F.Faithful] (X : C) :
    F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X) := by
  let : F.Braided := { m with braided := preservesCrossing_of_unique_braiding F }
  exact r.map_of_unique_pivot s F X

end CatLib
