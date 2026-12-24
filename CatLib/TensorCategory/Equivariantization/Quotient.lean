/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:18:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.QuotientAction
public import CatLib.TensorCategory.Equivariantization

/-! # Equivariant projection to a quotient

For a group-stable congruence we can project all equivariance maps.
If the congruence is also tensor-stable, the whole monoidal action
descends and the equivariant projection is strong monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction
open Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] ActionStable.quotientAction
variable (G : Type*) [Group G] {C : Type*} [Category* C] [CategoricalGroupAction G C]
    (r : HomRel C) [Congruence r] [ActionStable (Discrete G) r]
local notation "Q" => CategoryTheory.Quotient r
local notation "P" => CategoryTheory.Quotient.functor r

namespace EquivariantObject

/-- Project all components of an equivariant structure and all intertwiners. -/
def projectFunctor : EquivariantObject G C ⥤ EquivariantObject G Q where
  obj X := {
    obj := (P).obj X.obj
    u g := (P).mapIso (X.u g)
    mul g h := congrArg (P).map (X.mul g h) }
  map f := ⟨(P).map f.hom, fun g => congrArg (P).map (f.comm g)⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

end EquivariantObject

variable [MonoidalCategory C] [TensorStable r] [MonoidalGroupAction G C]

namespace ActionStable

/-- Each projected autoequivalence has the projected tensorator. -/
@[instance_reducible] def actMonoidal (g : G) : (act Q g).Monoidal :=
  let m := Functor.CoreMonoidal.ofLaxMonoidal (act C g)
  Functor.CoreMonoidal.toMonoidal {
    εIso := (P).mapIso (εIso (act C g))
    μIso X Y := (P).mapIso (μIso (act C g) X.as Y.as)
    μIso_hom_natural_left := by
      rintro _ _ ⟨f⟩ X
      exact congrArg (P).map (m.μIso_hom_natural_left f X.as)
    μIso_hom_natural_right := by
      rintro _ _ X ⟨f⟩
      exact congrArg (P).map (m.μIso_hom_natural_right X.as f)
    associativity X Y Z := congrArg (P).map (m.associativity X.as Y.as Z.as)
    left_unitality X := congrArg (P).map (m.left_unitality X.as)
    right_unitality X := congrArg (P).map (m.right_unitality X.as) }

attribute [local instance] actMonoidal

/-- The multiplication and unit isomorphisms remain monoidal. -/
@[instance_reducible] def monoidalAction : MonoidalGroupAction G Q where
  monoidal := actMonoidal G r
  mul_monoidal g h := {
    unit := congrArg (P).map ((inferInstance : (mulIso C g h).hom.IsMonoidal).unit)
    tensor X Y := congrArg (P).map ((inferInstance : (mulIso C g h).hom.IsMonoidal).tensor X.as Y.as) }
  one_monoidal := {
    unit := congrArg (P).map ((inferInstance : (oneIso G C).hom.IsMonoidal).unit)
    tensor X Y := congrArg (P).map ((inferInstance : (oneIso G C).hom.IsMonoidal).tensor X.as Y.as) }

end ActionStable

attribute [local instance] ActionStable.monoidalAction

namespace EquivariantObject
local notation "E" => projectFunctor G r

private theorem left_hom {X Y : EquivariantObject G Q} (Z : EquivariantObject G Q) (f : X ⟶ Y) :
    (Z ◁ f).hom = 𝟙 Z.obj ⊗ₘ f.hom := rfl

private theorem right_hom {X Y : EquivariantObject G Q} (f : X ⟶ Y) (Z : EquivariantObject G Q) :
    (f ▷ Z).hom = f.hom ⊗ₘ 𝟙 Z.obj := rfl

/-- Equivariant projection has identity unit and tensor comparisons downstairs. -/
instance projectFunctorMonoidal : (E).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := isoMk (Iso.refl _) (by
      intro g
      erw [Iso.refl_hom, Category.comp_id, (act Q g).map_id, Category.id_comp]
      rfl)
    μIso X Y := isoMk (Iso.refl _) (by
      intro g
      erw [Iso.refl_hom, Category.comp_id, (act Q g).map_id, Category.id_comp]
      rfl)
    μIso_hom_natural_left := by
      intros
      apply Hom.ext
      simp only [comp_hom, isoMk_hom_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl
    μIso_hom_natural_right := by
      intros
      apply Hom.ext
      simp only [comp_hom, isoMk_hom_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl
    associativity := by
      intros
      apply Hom.ext
      simp only [comp_hom, left_hom, right_hom, isoMk_hom_hom, Iso.refl_hom,
        id_tensorHom_id, Category.id_comp, Category.comp_id]
      erw [Category.id_comp, Category.comp_id]
      rfl
    left_unitality := by
      intros
      apply Hom.ext
      simp only [comp_hom, right_hom, isoMk_hom_hom, Iso.refl_hom, id_tensorHom_id,
        Category.id_comp]
      erw [Category.id_comp]
      rfl
    right_unitality := by
      intros
      apply Hom.ext
      simp only [comp_hom, left_hom, isoMk_hom_hom, Iso.refl_hom, id_tensorHom_id,
        Category.id_comp]
      erw [Category.id_comp]
      rfl }

end EquivariantObject
end CatLib
