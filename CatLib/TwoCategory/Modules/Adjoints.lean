/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:13:56 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Basic
public import CatLib.TwoCategory.Adjoints
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-! # Forgetting module actions and lifting adjoints

The forgetful strict pseudofunctor to `TwoVect k` is faithful on
2-cells. Adjoints in `ModCat k C` use the lineators constructed by
taking mates. Their triangles hold because the underlying triangles
hold in `Cat`. For a finite multitensor category, the module functor
categories are finite abelian, by EGNO §§7.11–7.12.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory MonoidalCategory Limits
universe v u w t
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C]
  {M N : ModCat.{v,u} k C}

/-- The forgetful strict pseudofunctor takes `M` to `M.toTwoVect`
and acts on each hom category by `forget M N`. -/
def forgetAction (k : Type w) [Field k] (C : Type t) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] :
    StrictPseudofunctor (ModCat.{v,u} k C) (TwoVect.{v,u} k) :=
  StrictPseudofunctor.mk' {
    obj := toTwoVect
    map := fun {M N} => (forget M N).obj
    map₂ := fun {M N} => (forget M N).map
    map₂_id := fun {M N} => (forget M N).map_id
    map₂_comp := fun {M N} => (forget M N).map_comp
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right := by
      intros
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_left_unitor := by
      intros
      erw [eqToHom_refl, Category.id_comp]
      rfl
    map₂_right_unitor := by
      intros
      erw [eqToHom_refl, Category.id_comp]
      rfl
    map₂_associator := by
      intros
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl }

/-- A module adjunction `d` supplies a bicategorical adjunction with
underlying unit `d.adj.unit` and counit `d.adj.counit`. -/
def adjunction {F : M ⟶ N} {G : N ⟶ M} (d : RightExactModuleFunctor.AdjunctionData F G) :
    Bicategory.Adjunction F G where
  unit := ObjectProperty.homMk (ModuleAdjunction.moduleUnit d.adj d.mate)
  counit := ObjectProperty.homMk (ModuleAdjunction.moduleCounit d.adj d.mate)
  left_triangle := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (congrArg Cat.Hom₂.toNatTrans d.adj.toCat.left_triangle))
  right_triangle := ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext
    (congrArg Cat.Hom₂.toNatTrans d.adj.toCat.right_triangle))

/-- Each action is exact in the sense that `P ⊙ₗ m` is projective
for every projective `P`, by semisimplicity of the target. -/
theorem exactAction (M : ModCat.{v,u} k C) : IsExactModuleAction C M :=
  fun _ _ _ => projective_of_semisimple M.semisimple _

variable [RigidCategory C]

section
variable [EnoughProjectives C]

/-- The right adjoint of `F`, with module structure from its counit. -/
def rightAdjointData (F : M ⟶ N) : Σ G : N ⟶ M, Bicategory.Adjunction F G := by
  let a := RightExactModuleFunctor.rightAdjointData F N.exactAction
  exact ⟨a.1, adjunction (F := F) (G := a.1) a.2⟩

/-- The left adjoint of `F`, with module structure from its unit. -/
def leftAdjointData (F : M ⟶ N) : Σ G : N ⟶ M, Bicategory.Adjunction G F := by
  let a := RightExactModuleFunctor.leftAdjointData F M.exactAction
  exact ⟨a.1, adjunction (F := a.1) (G := F) a.2⟩

instance hasAdjoints : HasAdjoints (ModCat.{v,u} k C) where
  isLeftAdjoint F := Bicategory.IsLeftAdjoint.mk (rightAdjointData F).2
  isRightAdjoint F := Bicategory.IsRightAdjoint.mk (leftAdjointData F).2
end

variable [MonoidalPreadditive C] [MonoidalLinear k C] [FiniteAbelianCategory k C]

/-- Each hom category `M ⟶ N` is abelian by the bimodule presentation. -/
instance homAbelian (M N : ModCat.{v,u} k C) : Abelian (M ⟶ N) :=
  RightExactModuleFunctor.abelian k C M N

/-- Each hom category `M ⟶ N` is finite over `k`. -/
instance homFinite (M N : ModCat.{v,u} k C) : FiniteAbelianCategory k (M ⟶ N) :=
  RightExactModuleFunctor.finiteAbelian k C M N

end CatLib.TwoCategory.ModCat
