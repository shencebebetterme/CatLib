/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:37:38 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Generated
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.FiniteSubcategory
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # The abelian ribbon subcategory of a balanced tensor category

Within the ambient tensor category, the objects on which a balancing
commutes with duality form an abelian tensor subcategory. Its inclusion
is exact. This gives a ribbon ambient category for a smaller additive
family, without requiring the smaller family to be closed under quotients.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidingTwist
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] (t : BraidingTwist C)

abbrev RibbonObjects := t.ribbonObjects.FullSubcategory

instance ribbonObjectsRigid : RigidCategory t.RibbonObjects :=
  FullRibbonSubcategory.rigid t.ribbonObjects t.ribbonObjects_dual

/-- The ribbon category uses the original duals, braiding and twist. -/
abbrev ribbonCategory : RibbonCategory t.RibbonObjects where
  ribbon := t.ribbonRestriction

theorem ribbonRestriction_trace {X : t.RibbonObjects} (f : X ⟶ X) :
    (t.ribbonRestriction.trace f).asHom.hom = t.toPivotal.leftTrace f.hom := rfl

section Abelian
variable [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

theorem isTensorSubcategory : IsTensorSubcategory t.ribbonObjects where
  unit := t.ribbonObjects_unit
  sum _ h := t.ribbonObjects_biproduct h
  subquotient := by
    rintro X Y ⟨S,i,p,hi,hp⟩ hY
    exact t.ribbonObjects.prop_of_epi p (t.ribbonObjects.prop_of_mono i hY)
  tensor := t.ribbonObjects_tensor
  dual := t.ribbonObjects_dual

theorem ribbonObjects_preservesLimits : PreservesFiniteLimits t.ribbonObjects.ι :=
  t.isTensorSubcategory.preservesFiniteLimits_ι

theorem ribbonObjects_preservesColimits : PreservesFiniteColimits t.ribbonObjects.ι :=
  t.isTensorSubcategory.preservesFiniteColimits_ι

variable (k : Type*) [Field k] [Linear k C]

instance ribbonObjectsLocallyFinite [LocallyFinite k C] : LocallyFinite k t.RibbonObjects := by
  have := t.ribbonObjects_preservesLimits
  have := t.ribbonObjects_preservesColimits
  exact LocallyFinite.of_faithful_exact k t.ribbonObjects.ι

theorem ribbonObjects_isTensorFunctor : IsTensorFunctor k t.ribbonObjects.ι := by
  have := t.ribbonObjects_preservesLimits
  have := t.ribbonObjects_preservesColimits
  exact { exactSeq := fun _ hs => hs.map_of_exact _ }

variable [MonoidalPreadditive C] [IsTensorCategory k C]

instance ribbonObjectsIsTensor : IsTensorCategory k t.RibbonObjects where
  unit_scalars := (bijective_algebraMap_end_map_iff k t.ribbonObjects.ι
    t.ribbonObjects.fullyFaithfulι (𝟙_ t.RibbonObjects)).mp
      (IsTensorCategory.unit_scalars (k := k) (C := C))

abbrev ribbonTensorCategory : TensorCategory k t.RibbonObjects :=
  TensorCategory.ofExisting k _

end Abelian
end CatLib.BraidingTwist
