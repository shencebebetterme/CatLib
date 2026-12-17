/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:27:22 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleFunctors
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Algebra.Group.TransferInstance

/-! # Pointwise linear structure on equivariant transformations

The equation `μᴳ (X ⊙ α_m) = α_{X ⊙ m} μᶠ` cuts out an additive subgroup
of natural transformations. Scalar multiplication is computed at every object.
-/

@[expose] public section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [Preadditive N]
  [∀ X : C, (actionLeft N X).Additive]

/-- Equivariant natural transformations form an additive subgroup of `Nat(F,G)`. -/
def homSubgroup (F G : ModuleFunctor C M N) : AddSubgroup (F.toFunctor ⟶ G.toFunctor) where
  carrier := {a | IsModuleNatTrans C a}
  zero_mem' X m := by
    change _ ≫ 0 = (actionLeft N X).map 0 ≫ _
    rw [Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  add_mem' {a b} ha hb X m := by
    change _ ≫ (a.app _ + b.app _) = (actionLeft N X).map (a.app m + b.app m) ≫ _
    rw [Preadditive.comp_add, Functor.map_add, Preadditive.add_comp, ha X m, hb X m]
    rfl
  neg_mem' {a} ha X m := by
    change _ ≫ (-(a.app _)) = (actionLeft N X).map (-a.app m) ≫ _
    rw [Preadditive.comp_neg, Functor.map_neg, Preadditive.neg_comp, ha X m]
    rfl

/-- Bundling the lineator equation identifies module maps with the subgroup of `Nat(F,G)`. -/
def homSubgroupEquiv (F G : ModuleFunctor C M N) : (F ⟶ G) ≃ homSubgroup F G where
  toFun a := ⟨a.hom, a.comm⟩
  invFun a := ⟨a.val, a.property⟩

instance : Preadditive (ModuleFunctor C M N) where
  homGroup F G := (homSubgroupEquiv F G).addCommGroup
  add_comp _ _ _ f g h := Hom.ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance : (forget (C := C) (M := M) (N := N)).Additive where map_add := by intros; rfl

variable (k : Type*) [Semiring k] [Linear k N] [∀ X : C, (actionLeft N X).Linear k]

instance : Linear k (ModuleFunctor C M N) where
  homModule F G := by
    letI : SMul k (F ⟶ G) := ⟨fun r a => ⟨r • a.hom, fun X m => by
      change _ ≫ (r • a.hom.app _) = (actionLeft N X).map (r • a.hom.app m) ≫ _
      rw [Linear.comp_smul, Functor.map_smul, Linear.smul_comp, a.comm X m]
      rfl⟩⟩
    exact Function.Injective.module k (forget.mapAddHom (X := F) (Y := G))
      forget.map_injective fun _ _ => rfl
  smul_comp _ _ _ r f g := Hom.ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := Hom.ext (Linear.comp_smul _ _ _ f.hom r g.hom)

instance : (forget (C := C) (M := M) (N := N)).Linear k where map_smul := by intros; rfl

end CatLib.ModuleFunctor
