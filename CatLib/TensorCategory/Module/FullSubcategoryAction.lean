/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:54:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomModuleFunctor
public import CatLib.TensorCategory.Module.ModuleFunctors

/-! # Restricting an action to a full subcategory

If `P(m) ⇒ P(X ⊙ m)`, the full subcategory on `P` inherits the action
and its inclusion is a module functor with identity lineator.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  (P : ObjectProperty M) (closed : ∀ (X : C) (m : M), P m → P (X ⊙ₗ m))

/-- Restrict `X ⊙ m` and the original action constraints to the objects satisfying `P`. -/
@[instance_reducible] def fullSubcategoryAction : MonoidalLeftAction C P.FullSubcategory where
  actionObj X m := ⟨X ⊙ₗ m.obj, closed X m.obj m.property⟩
  actionHomLeft f m := P.homMk (f ⊵ₗ m.obj)
  actionHomRight X {_ _} f := P.homMk (X ⊴ₗ f.hom)
  actionHom f g := P.homMk (f ⊙ₗₘ g.hom)
  actionAssocIso X Y m := P.isoMk (αₗ X Y m.obj)
  actionUnitIso m := P.isoMk (λₗ[C] m.obj)
  actionHom_def f g := P.hom_ext (MonoidalLeftAction.actionHom_def f g.hom)
  actionHomRight_id X m := P.hom_ext (MonoidalLeftAction.actionHomRight_id X m.obj)
  id_actionHomLeft X m := P.hom_ext (MonoidalLeftAction.id_actionHomLeft X m.obj)
  actionHom_comp f g p q := P.hom_ext (MonoidalLeftAction.actionHom_comp f g p.hom q.hom)
  actionAssocIso_hom_naturality f g h := P.hom_ext (MonoidalLeftAction.actionAssocIso_hom_naturality f g h.hom)
  actionUnitIso_hom_naturality f := P.hom_ext (MonoidalLeftAction.actionUnitIso_hom_naturality f.hom)
  whiskerLeft_actionHomLeft X {_ _} f m := P.hom_ext (MonoidalLeftAction.whiskerLeft_actionHomLeft X f m.obj)
  whiskerRight_actionHomLeft X f m := P.hom_ext (MonoidalLeftAction.whiskerRight_actionHomLeft X f m.obj)
  associator_actionHom X Y Z m := P.hom_ext (MonoidalLeftAction.associator_actionHom X Y Z m.obj)
  leftUnitor_actionHom X m := P.hom_ext (MonoidalLeftAction.leftUnitor_actionHom X m.obj)
  rightUnitor_actionHom X m := P.hom_ext (MonoidalLeftAction.rightUnitor_actionHom X m.obj)

/-- The inclusion preserves the action with identity isomorphisms `X ⊙ m ≅ X ⊙ m`. -/
def fullSubcategoryModuleInclusion : letI := fullSubcategoryAction P closed
    ModuleFunctor C P.FullSubcategory M := by
  letI := fullSubcategoryAction P closed
  letI : P.ι.LaxLeftLinear C := {
    μₗ := fun _ _ => 𝟙 _
    μₗ_naturality_left := by intros; simp; rfl
    μₗ_naturality_right := by intros; simp; rfl
    μₗ_associativity := by intros; simp; rfl
    μₗ_unitality := by intros; simp; rfl }
  letI (X : C) (m : P.FullSubcategory) : IsIso (Functor.LaxLeftLinear.μₗ P.ι X m) := inferInstanceAs (IsIso (𝟙 (X ⊙ₗ m.obj)))
  letI := ModuleInternalHom.leftLinearOfIsIso (C := C) P.ι
  exact ⟨P.ι⟩

end CatLib
