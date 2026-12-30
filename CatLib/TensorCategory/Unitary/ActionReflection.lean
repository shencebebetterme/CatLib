/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:05:16 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Action
public import CatLib.CategoryTheory.Dagger.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-! # Reflection of dagger actions by faithful module functors -/

@[expose] public section
namespace CatLib.Unitary.Modules.DaggerAction
open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
set_option backward.isDefEq.respectTransparency false

/-- A faithful dagger functor reflects compatibility of an action with
adjoints when its lineators are unitary. No semisimplicity or positivity
assumption is needed on any of the categories. -/
theorem of_faithful {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [DaggerCategory C] [DaggerCategory M] [DaggerCategory N] [DaggerAction C N]
    {F : M ⥤ N} [F.LeftLinear C] [F.Faithful] (h : PreservesDagger F)
    (u : ∀ (X : C) (m : M), IsUnitaryIso (Functor.LeftLinear.μₗIso F X m)) :
    DaggerAction C M := by
  have d (X : C) (m : M) : dagger (μₗ F X m) = δₗ F X m := u X m
  refine ⟨?_,?_,?_,?_⟩
  · intro X Y f m
    have a := congrArg dagger (μₗ_naturality_left F f m)
    rw [dagger_comp,dagger_comp,d,d,acting,← h,← δₗ_naturality_left] at a
    exact F.map_injective ((cancel_mono (δₗ F X m)).mp a.symm)
  · intro X m n f
    have a := congrArg dagger (μₗ_naturality_right F X f)
    rw [dagger_comp,dagger_comp,d,d,acted,← h,← h,← δₗ_naturality_right] at a
    exact F.map_injective ((cancel_mono (δₗ F X m)).mp a.symm)
  · intro X Y m
    have a := congrArg dagger (μₗ_associativity F X Y m)
    rw [dagger_comp,dagger_comp,dagger_comp,d,d,acted,d,dagger_assoc,← h,
      Category.assoc,δₗ_associativity_inv] at a
    exact F.map_injective ((cancel_mono (δₗ F (X ⊗ Y) m)).mp a)
  · intro m
    have a := congrArg dagger (μₗ_unitality (C := C) F m)
    rw [show dagger (λₗ[C] (F.obj m)).hom = (λₗ[C] (F.obj m)).inv from unit (C := C) (F.obj m),
      δₗ_unitality_inv,dagger_comp,d,← h] at a
    exact F.map_injective ((cancel_mono (δₗ F (𝟙_ C) m)).mp a.symm)

end CatLib.Unitary.Modules.DaggerAction
