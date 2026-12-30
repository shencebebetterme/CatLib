/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:51:54 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.ModuleFunctor
public import CatLib.TensorCategory.Unitary.Basic

/-! # The unitary monoidal structure on module endofunctors -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C]
    [DaggerCategory M] [MonoidalLeftAction C M]

instance : (unitaryFunctor C M M).IsMonoidal where
  prop_unit := unitary_id
  prop_tensor _ _ h k := unitary_comp h k

/-- Horizontal composition of module transformations preserves the
dagger. Associativity and unit constraints are pointwise identities. -/
instance [DaggerCategory C] [DaggerAction C M] :
    UnitaryMonoidalCategory (unitaryFunctor C M M).FullSubcategory where
  tensor_dagger {F G F' G'} a b := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    refine NatTrans.ext (funext fun m => ?_)
    change dagger (G.obj.toFunctor.map (a.hom.hom.app m) ≫ b.hom.hom.app (F'.obj.toFunctor.obj m)) =
      G'.obj.toFunctor.map (dagger (a.hom.hom.app m)) ≫ dagger (b.hom.hom.app (F.obj.toFunctor.obj m))
    rw [DaggerCategory.dagger_comp, ← G.property.1]
    exact ((dagger b).hom.hom.naturality (dagger (a.hom.hom.app m))).symm
  associator_unitary F G H :=
    ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (NatTrans.ext
      (funext fun m => DaggerCategory.dagger_id
        (H.obj.toFunctor.obj (G.obj.toFunctor.obj (F.obj.toFunctor.obj m))))))
  leftUnitor_unitary F :=
    ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (NatTrans.ext
      (funext fun m => DaggerCategory.dagger_id (F.obj.toFunctor.obj m))))
  rightUnitor_unitary F :=
    ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (NatTrans.ext
      (funext fun m => DaggerCategory.dagger_id (F.obj.toFunctor.obj m))))

end CatLib.Unitary.Modules
