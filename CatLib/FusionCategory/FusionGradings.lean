/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.FusionRing.Grading.UniversalGrading

/-! # Component subcategories and the universal grading (§§4.3 and 4.14) -/

@[expose] public section
noncomputable section

namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical

/-- Given summands `U` and `V` of the tensor unit, the block `Cᵢⱼ` is the essential
image of tensoring an arbitrary object with `U` on the left and `V` on the right. -/
def tensorUnitBlock {C : Type*} [Category* C] [MonoidalCategory C] (U V : C) : ObjectProperty C :=
  fun X => ∃ Y : C, Nonempty ((U ⊗ Y) ⊗ V ≅ X)

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
  [Fintype (SimpleClass C)]

/-- A grading of a split fusion category by `G`, given on its simple classes, is
a grading of its based ring. The relations use the actual fusion multiplicities in `C`. -/
abbrev FusionGrading (G : Type*) [Group G] := (fusionPositiveBasis (C := C) k).Grading G

/-- The universal grading group of a fusion category over an algebraically closed field,
constructed from the set of simple classes and the multiplication in its Grothendieck ring. -/
abbrev fusionUniversalGradingGroup := (fusionPositiveBasis (C := C) k).UniversalGradingGroup

/-- Canonical simple degrees in the universal grading group of `C`. -/
def fusionUniversalGrading : FusionGrading k C (fusionUniversalGradingGroup k C) :=
  (fusionPositiveBasis (C := C) k).universalGrading

/-- Every element of the universal grading group occurs as the degree of some simple of `C`. -/
theorem fusionUniversalGrading_faithful :
    Function.Surjective (fusionUniversalGrading k C).degree :=
  (fusionBasedRingData (C := C) k).universalGrading_faithful (fusionBasedRingData_isFusion (C := C) k).2

/-- The full subcategory of degree `g` consists of objects all of whose simple
summands have degree `g`. A nonzero arrow from a simple detects such a summand. -/
def FusionGrading.component {G : Type*} [Group G] (d : FusionGrading k C G) (g : G) :
    ObjectProperty C :=
  fun X => ∀ (i : SimpleClass C), (∃ f : i.rep ⟶ X, f ≠ 0) → d.degree i = g

end CatLib
