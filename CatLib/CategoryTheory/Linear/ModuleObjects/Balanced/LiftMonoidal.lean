/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:12:16 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.LiftTriple
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.LiftUnit


/-! # A right exact monoidal functor induces a strong monoidal functor on modules
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]

open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal
variable (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
local notation "G" => lift k K F
local notation "L" => CategoryTheory.Functor.obj (lift k K F)
variable [PreservesFiniteColimits F]

variable (k K) in
def liftCore : (lift k K F).CoreMonoidal where
  εIso := liftUnit k K F
  μIso := liftTensor F
  μIso_hom_natural_left f X := by
    have e := liftTensor_natural F f (𝟙 X)
    rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at e
    exact e
  μIso_hom_natural_right X f := by
    have e := liftTensor_natural F (𝟙 X) f
    rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at e
    exact e
  associativity := lift_assoc F
  left_unitality := lift_left F
  right_unitality := lift_right F

scoped instance liftMonoidal : (lift k K F).Monoidal := (liftCore k K F).toMonoidal

@[reassoc] theorem lift_μ (X Y : ModuleObjects k K C) :
    q (L X) (L Y) ≫ hom (μ G X Y) = μ F X.obj Y.obj ≫ F.map (q X Y) :=
  q_liftTensor F X Y

@[reassoc] theorem lift_δ (X Y : ModuleObjects k K C) :
    F.map (q X Y) ≫ hom (δ G X Y) = δ F X.obj Y.obj ≫ q (L X) (L Y) :=
  q_compareInv F X Y

variable (k K) in
@[reassoc] theorem lift_ε :
    gen k K (𝟙_ D) ≫ hom (ε G) = ε F ≫ F.map (gen k K (𝟙_ C)) :=
  gen_liftUnit k K F

end CatLib.ModuleObjects.Balanced
