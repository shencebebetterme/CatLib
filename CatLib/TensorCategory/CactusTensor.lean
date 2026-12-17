/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:20:20 +08:00
-/
module

public import CatLib.TensorCategory.CactusRigid
public import CatLib.TensorCategory.FiniteSubcategory
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Tensor categories of good objects for a cactus crossing

The full subcategory inherits the ambient abelian and linear structures.
Its inclusion is an exact tensor functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cactus
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  [Abelian C] (c : Cactus C)

theorem isTensorSubcategory : IsTensorSubcategory c.good where
  unit := c.good_unit
  sum _ h := c.good_biproduct h
  subquotient := by
    rintro X Y ⟨S,i,p,hi,hp⟩ hY
    exact c.good.prop_of_epi p (c.good.prop_of_mono i hY)
  tensor := c.good_tensor
  dual h := ⟨c.good_leftDual h, c.good_rightDual h⟩

instance : c.good.ContainsZero := c.isTensorSubcategory.containsZero

theorem preservesLimits : PreservesFiniteLimits c.good.ι :=
  c.isTensorSubcategory.preservesFiniteLimits_ι

theorem preservesColimits : PreservesFiniteColimits c.good.ι :=
  c.isTensorSubcategory.preservesFiniteColimits_ι

variable (k : Type*) [Field k] [Linear k C]

theorem isTensorFunctor : IsTensorFunctor k c.good.ι := by
  have := c.preservesLimits
  have := c.preservesColimits
  exact { exactSeq := fun _ hs => hs.map_of_exact _ }

instance locallyFinite [LocallyFinite k C] : LocallyFinite k c.good.FullSubcategory := by
  have := c.preservesLimits
  have := c.preservesColimits
  exact LocallyFinite.of_faithful_exact k c.good.ι

variable [MonoidalPreadditive C] [IsTensorCategory k C]

instance isTensor : IsTensorCategory k c.good.FullSubcategory where
  unit_scalars := (bijective_algebraMap_end_map_iff k c.good.ι
    c.good.fullyFaithfulι (𝟙_ c.good.FullSubcategory)).mp
      (IsTensorCategory.unit_scalars (k := k) (C := C))

/-- The tensor structure with the original duality and crossing. -/
abbrev tensorCategory : TensorCategory k c.good.FullSubcategory :=
  TensorCategory.ofExisting k _

end CatLib.Cactus
