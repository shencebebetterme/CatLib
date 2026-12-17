/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:56:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleEndofunctor
public import CatLib.TensorCategory.Module.ModuleFunctorLinear
public import CatLib.CategoryTheory.Monoidal.OppositeLinear

/-! # Pointwise linear structure on bimodule transformations

The hom space is the intersection of the subgroups cut out by the two
lineator squares. Each condition is stable under multiplication by scalars.
-/

@[expose] public section
namespace CatLib.BimoduleFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [MonoidalRightAction D M] [MonoidalRightAction D N] [BimoduleCategory C D M]
    [BimoduleCategory C D N] [Preadditive N] [∀ X : C, (actionLeft N X).Additive]
    [∀ Y : D, (MonoidalRightAction.actionRight N Y).Additive]

local instance rightAdditive (Y : Dᴹᵒᵖ) : (actionLeft N Y).Additive :=
  inferInstanceAs (MonoidalRightAction.actionRight N Y.unmop).Additive

/-- Impose equivariance under both actions on an ordinary natural transformation. -/
def homSubgroup (F G : BimoduleFunctor C D M N) : AddSubgroup (F.toFunctor ⟶ G.toFunctor) :=
  ModuleFunctor.homSubgroup F.toModuleFunctor G.toModuleFunctor ⊓
    ModuleFunctor.homSubgroup F.asRight G.asRight

/-- Bundle the two equivariance proofs as membership of the intersection. -/
def homSubgroupEquiv (F G : BimoduleFunctor C D M N) : (F ⟶ G) ≃ homSubgroup F G where
  toFun a := ⟨a.hom, a.left, a.right⟩
  invFun a := ⟨a.val, a.property.1, a.property.2⟩

instance : Preadditive (BimoduleFunctor C D M N) where
  homGroup F G := (homSubgroupEquiv F G).addCommGroup
  add_comp _ _ _ f g h := Hom.ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance : (forget (C := C) (D := D) (M := M) (N := N)).Additive where
  map_add := by intros; rfl

@[simp] theorem add_hom {F G : BimoduleFunctor C D M N} (f g : F ⟶ G) :
    (f + g).hom = f.hom + g.hom := rfl

variable (k : Type*) [Semiring k] [Linear k N] [∀ X : C, (actionLeft N X).Linear k]
    [∀ Y : D, (MonoidalRightAction.actionRight N Y).Linear k]

local instance rightLinearAction (Y : Dᴹᵒᵖ) : (actionLeft N Y).Linear k :=
  inferInstanceAs ((MonoidalRightAction.actionRight N Y.unmop).Linear k)

instance : Linear k (BimoduleFunctor C D M N) where
  homModule F G := by
    letI : SMul k (F ⟶ G) := ⟨fun r a =>
      ⟨r • a.hom, (r • a.asLeft).comm, (r • a.asRight).comm⟩⟩
    exact Function.Injective.module k (forget.mapAddHom (X := F) (Y := G))
      forget.map_injective fun _ _ => rfl
  smul_comp _ _ _ r f g := Hom.ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := Hom.ext (Linear.comp_smul _ _ _ f.hom r g.hom)

instance : (forget (C := C) (D := D) (M := M) (N := N)).Linear k where
  map_smul := by intros; rfl

@[simp] theorem smul_hom {F G : BimoduleFunctor C D M N} (r : k) (f : F ⟶ G) :
    (r • f).hom = r • f.hom := rfl

end CatLib.BimoduleFunctor
