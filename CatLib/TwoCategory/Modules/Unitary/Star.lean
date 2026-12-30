/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:06:32 +08:00
-/
module

public import CatLib.TwoCategory.LocallyFiniteSemisimple
public import CatLib.TwoCategory.Modules.Unitary.Basic
public import CatLib.TwoCategory.StateSum.Unitary.Basic

/-! # C*-structure on the bicategory of unitary module categories

The local adjoint is the pointwise adjoint of module natural transformations.
A separator supplies the C*-norm. Both whiskerings preserve adjoints, and
the coherence isomorphisms are identities on underlying components.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.UnitaryModCat
open CategoryTheory MonoidalCategory Unitary.Modules
open scoped Bicategory
universe v u t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {C : Type t} [Category.{v} C] [UFC C]

instance homPreadditive (M N : UnitaryModCat.{v,u} C) : Preadditive (M ⟶ N) :=
  inferInstanceAs (Preadditive (Hom M N))

instance homLinear (M N : UnitaryModCat.{v,u} C) : Linear ℂ (M ⟶ N) :=
  inferInstanceAs (Linear ℂ (Hom M N))

instance homCStar (M N : UnitaryModCat.{v,u} C) : CStarCategory (M ⟶ N) :=
  functorCStar C N.base M.base.semisimple

instance homAbelian (M N : UnitaryModCat.{v,u} C) : Abelian (M ⟶ N) :=
  functorAbelian C M.base.semisimple N.base.semisimple

instance homFinite (M N : UnitaryModCat.{v,u} C) : FiniteAbelianCategory ℂ (M ⟶ N) :=
  (functor_finite_semisimple C M.base.semisimple N.base.semisimple).1

theorem hom_semisimple {M N : UnitaryModCat.{v,u} C} (F : M ⟶ N) :
    IsFiniteSemisimple F :=
  (functor_finite_semisimple C M.base.semisimple N.base.semisimple).2 F

instance locallyLinear : LocallyLinear ℂ (UnitaryModCat.{v,u} C) where
  whiskerLeft_add _ _ _ _ _ := rfl
  add_whiskerRight a b F :=
    cell_ext (LocallyAdditive.add_whiskerRight (image a) (image b) (down F))
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight r a F :=
    cell_ext (LocallyLinear.smul_whiskerRight r (image a) (down F))

instance locallyFiniteSemisimple : LocallyFiniteSemisimple ℂ (UnitaryModCat.{v,u} C) :=
  LocallyFiniteSemisimple.of_finiteAbelian homFinite hom_semisimple

variable {M N : UnitaryModCat.{v,u} C}

/-- A module natural isomorphism is unitary exactly when each component is. -/
theorem unitary_iff {F G : M ⟶ N} (i : F ≅ G) :
    IsUnitaryIso i ↔ ∀ m : M.base, dagger (i.hom.hom.hom.app m) = i.inv.hom.hom.app m := by
  constructor
  · intro h m
    exact congrArg (fun a : G ⟶ F => a.hom.hom.app m) h
  exact fun h => ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (NatTrans.ext (funext h)))

instance cStarBicategory : CStarBicategory (UnitaryModCat.{v,u} C) where
  left F _ _ a := rfl
  right a G := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact NatTrans.ext (funext fun m => (G.property.1 (a.hom.hom.app m)).symm)
  assoc F G H := (unitary_iff _).mpr fun m =>
    DaggerCategory.dagger_id (H.obj.toFunctor.obj (G.obj.toFunctor.obj (F.obj.toFunctor.obj m)))
  unitLeft F := (unitary_iff _).mpr fun m => DaggerCategory.dagger_id (F.obj.toFunctor.obj m)
  unitRight F := (unitary_iff _).mpr fun m => DaggerCategory.dagger_id (F.obj.toFunctor.obj m)

end CatLib.TwoCategory.UnitaryModCat
