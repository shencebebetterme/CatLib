/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:22:57 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.CategoryTheory.Dagger.FullyFaithful
public import CatLib.TensorCategory.Unitary.Basic

/-! # The inherited unitary structure on a full fusion subcategory

Fullness gives closure under adjoints. The inclusion preserves tensor
products, associators and unit constraints on the nose.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [CategoryTheory.Category C] [UFC C] [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses ℂ C)

/-- Keep the same objects, multiplication and inclusion as in the underlying
full fusion subcategory. -/
@[instance_reducible] def unitaryFusionCategory : UFC S.Category := by
  let := CStarCategory.ofFullyFaithful S.property.fullyFaithfulι
  refine { S.fusionCategory with cstar := inferInstance, unitaryMonoidal := ?_ }
  constructor
  · intro X Y U V f g
    apply S.property.ι.map_injective
    exact UnitaryMonoidalCategory.tensor_dagger (S.property.ι.map f) (S.property.ι.map g)
  · intro X Y Z
    apply S.property.ι.map_injective
    exact UnitaryMonoidalCategory.associator_unitary X.obj Y.obj Z.obj
  · intro X
    apply S.property.ι.map_injective
    exact UnitaryMonoidalCategory.leftUnitor_unitary X.obj
  · intro X
    apply S.property.ι.map_injective
    exact UnitaryMonoidalCategory.rightUnitor_unitary X.obj

theorem inclusion_dagger {X Y : S.Category} (f : X ⟶ Y) :
    letI := S.unitaryFusionCategory
    S.property.ι.map (dagger f) = dagger (S.property.ι.map f) := rfl

end CatLib.ClosedSimpleClasses
