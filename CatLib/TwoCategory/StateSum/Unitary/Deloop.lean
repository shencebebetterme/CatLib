/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:58:31 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Basic
public import CatLib.TwoCategory.Single
public import CatLib.TensorCategory.Unitary.StandardDuality

/-! # Delooping and taking loops in the unitary setting

The one-object bicategory of a unitary fusion category is locally a
finite semisimple C*-category. Conversely, at any simple object of a
locally finite semisimple C*-bicategory with adjoints, the endomorphism
category has an intrinsic unitary fusion structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

section Single
variable (C : Type*) [Category* C] [MonoidalCategory C]

instance singleDagger [DaggerCategory C] (X Y : MonoidalSingleObj C) :
    DaggerCategory (X ⟶ Y) := inferInstanceAs (DaggerCategory C)

instance singleDaggerBicategory [DaggerCategory C] [UnitaryMonoidalCategory C] :
    DaggerBicategory (MonoidalSingleObj C) where
  left f _ _ v := UnitaryMonoidalCategory.dagger_whiskerLeft (f : C) v
  right u p := UnitaryMonoidalCategory.dagger_whiskerRight u (p : C)
  assoc f g h := UnitaryMonoidalCategory.associator_unitary (f : C) g h
  unitLeft f := UnitaryMonoidalCategory.leftUnitor_unitary (f : C)
  unitRight f := UnitaryMonoidalCategory.rightUnitor_unitary (f : C)

variable [Abelian C] [Linear ℂ C] [CStarCategory C]

instance singleCStar (X Y : MonoidalSingleObj C) : CStarCategory (X ⟶ Y) :=
  inferInstanceAs (CStarCategory C)

/-- The deloop of any bilinear unitary tensor category with abelian underlying
category is a C*-bicategory with its original dagger. -/
instance singleCStarBicategory [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [UnitaryMonoidalCategory C] : CStarBicategory (MonoidalSingleObj C) where

end Single

/-- A unitary fusion category gives a C*-bicategory with adjoints
and locally finite semisimple hom categories. -/
theorem deloop_unitary (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    CStarBicategory (MonoidalSingleObj C) ∧
    LocallyFiniteSemisimple ℂ (MonoidalSingleObj C) ∧ HasAdjoints (MonoidalSingleObj C) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

section Loops
variable {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear ℂ (X ⟶ Y)] [∀ X Y : B, CStarCategory (X ⟶ Y)]
  [CStarBicategory B] [LocallyFiniteSemisimple ℂ B] [HasAdjoints B]

/-- The loop fusion category at a simple object uses exactly the original
horizontal composition, dagger, and norm. -/
@[instance_reducible] def endUnitaryFusion (X : B) [SimpleObject X] :
    UnitaryFusionCategory (EndMonoidal X) where
  toFusionCategory := endFusion ℂ X
  cstar := inferInstanceAs (CStarCategory (X ⟶ X))
  unitaryMonoidal := DaggerBicategory.endUnitary X

/-- The adjoint supplied by the loop fusion structure is the local dagger. -/
theorem loops_dagger (X : B) [SimpleObject X] {f g : X ⟶ X} (u : f ⟶ g) :
    (endUnitaryFusion X).cstar.toDaggerCategory.dagger u = dagger u := rfl

end Loops
end CatLib.TwoCategory
