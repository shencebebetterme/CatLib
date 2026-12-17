/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:10:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullSubcategoryAction
public import CatLib.TensorCategory.Module.BalancedLeftAction
public import CatLib.TensorCategory.Module.ModuleFunctors
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Abelian.Subcategory

/-! # Restriction to a monoidal subcategory and the balanced action -/

@[expose] public section
noncomputable section
namespace CatLib.SubcategoryAction
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (D : ObjectProperty C) [D.IsMonoidal]
    (M : Type*) [Category* M] [MonoidalLeftAction C M]

open MonoidalLeftAction in
/-- Restriction with the original action constraints. -/
@[instance_reducible] def left : MonoidalLeftAction D.FullSubcategory M where
  actionObj X m := X.obj ⊙ₗ m
  actionHomLeft f m := f.hom ⊵ₗ m
  actionHomRight X {_ _} f := X.obj ⊴ₗ f
  actionHom f g := f.hom ⊙ₗₘ g
  actionAssocIso X Y m := αₗ X.obj Y.obj m
  actionUnitIso m := λₗ[C] m
  actionHom_def f g := actionHom_def f.hom g
  actionHomRight_id X m := actionHomRight_id X.obj m
  id_actionHomLeft X m := id_actionHomLeft X.obj m
  actionHom_comp f g p q := actionHom_comp f.hom g.hom p q
  actionAssocIso_hom_naturality f g h := actionAssocIso_hom_naturality f.hom g.hom h
  actionUnitIso_hom_naturality f := actionUnitIso_hom_naturality (C := C) f
  whiskerLeft_actionHomLeft X {_ _} f m := whiskerLeft_actionHomLeft X.obj f.hom m
  whiskerRight_actionHomLeft X f m := whiskerRight_actionHomLeft X.obj f.hom m
  associator_actionHom X Y Z m := associator_actionHom X.obj Y.obj Z.obj m
  leftUnitor_actionHom X m := leftUnitor_actionHom X.obj m
  rightUnitor_actionHom X m := rightUnitor_actionHom X.obj m

open MonoidalRightAction in
/-- Right tensor multiplication of `C` by its subcategory. -/
@[instance_reducible] def right : MonoidalRightAction D.FullSubcategory C where
  actionObj m X := m ⊗ X.obj
  actionHomLeft f X := f ▷ X.obj
  actionHomRight m {_ _} f := m ◁ f.hom
  actionHom f g := f ⊗ₘ g.hom
  actionAssocIso m X Y := (α_ m X.obj Y.obj).symm
  actionUnitIso m := ρ_ m
  actionHom_def f g := actionHom_def f g.hom
  actionHomRight_id X m := actionHomRight_id X.obj m
  id_actionHomLeft X m := id_actionHomLeft X.obj m
  actionHom_comp f g p q := actionHom_comp f g p.hom q.hom
  actionAssocIso_hom_naturality f g h := actionAssocIso_hom_naturality f g.hom h.hom
  actionUnitIso_hom_naturality f := actionUnitIso_hom_naturality (C := C) f
  actionHomRight_whiskerRight f X m := actionHomRight_whiskerRight f.hom X.obj m
  whiskerRight_actionHomLeft X {_ _} f m := whiskerRight_actionHomLeft X.obj f.hom m
  actionHom_associator X Y Z m := actionHom_associator X.obj Y.obj Z.obj m
  actionHom_leftUnitor X m := actionHom_leftUnitor X.obj m
  actionHom_rightUnitor X m := actionHom_rightUnitor X.obj m

attribute [local instance] left right
open MonoidalLeftAction

theorem linear (k : Type*) [Field k] [Abelian C] [Linear k C] [Abelian M] [Linear k M]
    [D.ContainsZero] [D.IsClosedUnderKernels] [D.IsClosedUnderCokernels] [D.IsClosedUnderFiniteProducts]
     [LinearModuleCategory C M k]
    [PreservesFiniteLimits D.ι] [PreservesFiniteColimits D.ι] :
    LinearModuleCategory D.FullSubcategory M k where
  additive_left X := inferInstanceAs (actionLeft M X.obj).Additive
  linear_left X := inferInstanceAs ((actionLeft M X.obj).Linear k)
  linear_right m := inferInstanceAs ((D.ι ⋙ actionRight C m).Linear k)
  leftExact_right m := inferInstanceAs (PreservesFiniteLimits (D.ι ⋙ actionRight C m))
  rightExact_right m := inferInstanceAs (PreservesFiniteColimits (D.ι ⋙ actionRight C m))

variable {M} (N : ObjectProperty M)
    (closed : ∀ (X : D.FullSubcategory) (n : M), N n → N (X.obj ⊙ₗ n))

/-- The action pairing `C × N → M` with balancing over `D`. -/
def balanced :
    letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
    BalancedBifunctor D.FullSubcategory C N.FullSubcategory M := by
  letI := fullSubcategoryAction (C := D.FullSubcategory) N closed
  exact {
    toFunctor := {
      obj z := z.1 ⊙ₗ z.2.obj
      map f := f.1 ⊙ₗₘ f.2.hom
      map_id z := (BalancedBifunctor.leftAction C M).toFunctor.map_id (z.1,z.2.obj)
      map_comp f g := actionHom_comp f.1 g.1 f.2.hom g.2.hom }
    balance m x n := αₗ m x.obj n.obj
    naturality f g h := actionAssocIso_hom_naturality f g.hom h.hom
    associativity m x y n := (BalancedBifunctor.leftAction C M).associativity m x.obj y.obj n.obj
    unit m n := (BalancedBifunctor.leftAction C M).unit m n.obj }

end CatLib.SubcategoryAction
