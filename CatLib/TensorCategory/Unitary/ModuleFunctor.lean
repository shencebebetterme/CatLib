/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:44:58 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.NaturalTransformation
public import CatLib.CategoryTheory.Dagger.Positive
public import CatLib.TensorCategory.Unitary.Action
public import CatLib.TensorCategory.Module.ModuleFunctorLinear

/-! # Dagger category of unitary module functors

The adjoint of a module transformation is again equivariant when the
lineators on both sides are unitary. This needs no finiteness hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
set_option backward.isDefEq.respectTransparency false

variable (C M N : Type*) [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [DaggerCategory M] [DaggerCategory N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- A dagger functor with unitary lineators. -/
def unitaryFunctor : ObjectProperty (ModuleFunctor C M N) := fun F =>
  PreservesDagger F.toFunctor ∧
    ∀ (X : C) (m : M), IsUnitaryIso (Functor.LeftLinear.μₗIso F.toFunctor X m)

variable {C M N}

theorem unitary_id : unitaryFunctor C M M (ModuleFunctor.id C M) :=
  ⟨fun _ => rfl, fun _ _ => DaggerCategory.dagger_id _⟩

theorem unitary_comp {P : Type*} [Category* P] [MonoidalLeftAction C P] [DaggerCategory P]
    {F : ModuleFunctor C M N} {G : ModuleFunctor C N P}
    (h : unitaryFunctor C M N F) (k : unitaryFunctor C N P G) :
    unitaryFunctor C M P (F.comp G) := by
  constructor
  · intro A B f
    change G.toFunctor.map (F.toFunctor.map (dagger f)) = _
    rw [h.1, k.1]
    rfl
  intro X m
  change dagger (μₗ G.toFunctor X (F.toFunctor.obj m) ≫ G.toFunctor.map (μₗ F.toFunctor X m)) =
    G.toFunctor.map (δₗ F.toFunctor X m) ≫ δₗ G.toFunctor X (F.toFunctor.obj m)
  rw [DaggerCategory.dagger_comp, ← k.1]
  exact congrArg₂ (· ≫ ·) (congrArg G.toFunctor.map (h.2 X m)) (k.2 X _)

variable [DaggerCategory C] [DaggerAction C N]
local notation "U" => ObjectProperty.FullSubcategory (unitaryFunctor C M N)

/-- Pointwise adjoint on equivariant natural transformations. -/
def adjoint {F G : U} (a : F ⟶ G) : G ⟶ F := ObjectProperty.homMk {
  hom := PreservesDagger.adjoint F.property.1 G.property.1 a.hom.hom
  comm X m := by
    have e := congrArg dagger (a.hom.comm X m)
    have f : dagger (μₗ F.obj.toFunctor X m) = δₗ F.obj.toFunctor X m := F.property.2 X m
    have g : dagger (μₗ G.obj.toFunctor X m) = δₗ G.obj.toFunctor X m := G.property.2 X m
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, f, g, DaggerAction.acted] at e
    apply (cancel_mono (δₗ F.obj.toFunctor X m)).mp
    simp only [PreservesDagger.adjoint_app, Category.assoc, e,
      Functor.LeftLinear.μₗ_comp_δₗ, Functor.LeftLinear.μₗ_comp_δₗ_assoc, Category.comp_id] }

instance : DaggerCategory U where
  dagger := adjoint
  dagger_id F := ObjectProperty.hom_ext _
    (ModuleFunctor.Hom.ext (PreservesDagger.adjoint_id F.property.1))
  dagger_comp {F G H} a b := ObjectProperty.hom_ext _
    (ModuleFunctor.Hom.ext (PreservesDagger.adjoint_comp F.property.1 G.property.1 H.property.1
      a.hom.hom b.hom.hom))
  dagger_dagger {F G} a := ObjectProperty.hom_ext _
    (ModuleFunctor.Hom.ext (PreservesDagger.adjoint_adjoint F.property.1 G.property.1 a.hom.hom))

@[simp] theorem dagger_app {F G : U} (a : F ⟶ G) (m : M) :
    (dagger a).hom.hom.app m = dagger (a.hom.hom.app m) := rfl

variable [Preadditive N] [Linear ℂ N] [DaggerLinear N]
  [∀ X : C, (actionLeft N X).Additive] [∀ X : C, (actionLeft N X).Linear ℂ]

instance : DaggerLinear U where
  add a b := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (NatTrans.ext (funext fun m => DaggerLinear.add (a.hom.hom.app m) (b.hom.hom.app m))))
  smul z a := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (NatTrans.ext (funext fun m => DaggerLinear.smul z (a.hom.hom.app m))))

instance [IsProperDagger N] : IsProperDagger U where
  eq_zero_of_dagger_comp_self a h := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (NatTrans.ext (funext fun m => IsProperDagger.eq_zero_of_dagger_comp_self
      (a.hom.hom.app m) (congrArg (fun t => t.hom.hom.app m) h))))

end CatLib.Unitary.Modules
