/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:22:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TargetRigid

/-! # Lifting a functor and half-braidings to the marked target -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type 1} [Category.{0} C] {k : Type} [Field k] [FusionCategory k C]


namespace TargetTags
variable (P : TargetTags k C)


def crossing {X : Obj P} (c : HalfBraiding ((eval P).obj X)) : HalfBraiding X where
  β Y := InducedCategory.isoMk (c.β ((eval P).obj Y))
  monoidal Y Z := InducedCategory.hom_ext (c.monoidal ((eval P).obj Y) ((eval P).obj Z))
  naturality f := InducedCategory.hom_ext (c.naturality ((eval P).map f))

variable {D : Type 1} [Category.{0} D] [FusionCategory k D] (F : D ⥤ C)

def lift : D ⥤ Obj P where
  obj X := bare P (F.obj X)
  map f := InducedCategory.homMk (F.map f)
  map_id X := InducedCategory.hom_ext (F.map_id X)
  map_comp f g := InducedCategory.hom_ext (F.map_comp f g)

instance [F.Additive] : (lift P F).Additive where
  map_add {_X _Y f g} := InducedCategory.hom_ext (F.map_add (f := f) (g := g))

instance [F.Additive] [F.Linear k] : (lift P F).Linear k where
  map_smul f a := InducedCategory.hom_ext (F.map_smul a f)

open Functor.LaxMonoidal Functor.Monoidal

instance [F.Monoidal] : (lift P F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := InducedCategory.isoMk (εIso F)
  μIso := fun X Y => InducedCategory.isoMk (μIso F X Y)
  μIso_hom_natural_left := fun f Y => InducedCategory.hom_ext (μ_natural_left F f Y)
  μIso_hom_natural_right := fun X f => InducedCategory.hom_ext (μ_natural_right F X f)
  associativity := fun X Y Z => InducedCategory.hom_ext (associativity F X Y Z)
  left_unitality := fun X => InducedCategory.hom_ext (left_unitality F X)
  right_unitality := fun X => InducedCategory.hom_ext (right_unitality F X)
}

theorem eval_μ [F.Monoidal] (X Y : D) :
    (eval P).map (μ (lift P F) X Y) = μ F X Y := rfl

end TargetTags
end CatLib.Frobenius
