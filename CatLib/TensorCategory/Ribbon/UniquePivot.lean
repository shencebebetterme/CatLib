/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:42:28 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Balancing
public import CatLib.TensorCategory.Ribbon.Pullback
public import CatLib.TensorCategory.RibbonEquivalence

/-! # Twists and ribbon equivalence when the pivot is unique

The Drinfeld correspondence turns uniqueness of a pivot into uniqueness
of a balancing. The pullback of a ribbon structure along a braided
embedding then agrees with the source ribbon structure.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
    [Subsingleton (PivotalStructure C)]

theorem BraidingTwist.subsingleton_of_unique_pivot (C : Type*) [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Subsingleton (PivotalStructure C)] : Subsingleton (BraidingTwist C) :=
  ⟨fun _ _ => (braidingTwistEquivPivotal C).injective (Subsingleton.elim _ _)⟩

theorem RibbonStructure.subsingleton_of_unique_pivot (C : Type*) [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Subsingleton (PivotalStructure C)] : Subsingleton (RibbonStructure C) := by
  refine ⟨fun ⟨r,_⟩ ⟨s,_⟩ => ?_⟩
  cases (BraidingTwist.subsingleton_of_unique_pivot C).elim r s
  rfl

theorem RibbonStructure.map_of_unique_pivot (r : RibbonStructure C) (s : RibbonStructure D)
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Braided] (X : C) :
    F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X) := by
  rw [(subsingleton_of_unique_pivot C).elim r (s.pullback F)]
  exact s.map_pullback F X

theorem RibbonStructure.ribbon_iff_braided_of_unique_pivot (k : Type*) [Field k]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
    (r : RibbonStructure C) (s : RibbonStructure D) :
    TensorCategory.IsRibbonEquivalent k r.θ s.θ ↔ TensorCategory.IsBraidedEquivalent k C D := by
  constructor
  · rintro ⟨_,_,F,b,h,g,_⟩
    exact ⟨F,b,h,g⟩
  · rintro ⟨F,b,h,g⟩
    exact ⟨r.isRibbonTwist,s.isRibbonTwist,F,b,h,g,r.map_of_unique_pivot s F⟩

end CatLib
