/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:53:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # The tensor equivalence with regular module endofunctors

With tensor product in diagrammatic composition order, right translation is a
strong monoidal functor `C ⥤ Fun_C(C,C)`. Its inverse is evaluation at `𝟙_ C`.
The construction needs no duality or exactness assumptions.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C]

attribute [local instance] endofunctorMonoidalCategory

/-- The regular comparison sends the unit to right translation by the unit via `ρ⁻¹`. -/
def regularActionUnitIso : 𝟙_ (ModuleFunctor C C C) ≅
    (regularAction C C).obj (𝟙_ C) := by
  let e : (id C C).toFunctor ≅ (actionRightModuleFunctor (C := C) (𝟙_ C)).toFunctor := Functor.Monoidal.εIso (tensoringRight C)
  have h : IsModuleNatTrans C (F := (id C C).toFunctor)
      (G := (actionRightModuleFunctor (C := C) (𝟙_ C)).toFunctor) e.hom := by
    intro X m
    change 𝟙 _ ≫ (ρ_ (X ⊗ m)).inv = X ◁ (ρ_ m).inv ≫ (α_ X m _).inv
    monoidal
  exact isoMk e h (h.inv e)

/-- The tensorator for consecutive right translations has components `α_{m,X,Y}`. -/
def regularActionTensorIso (X Y : C) :
    (regularAction C C).obj X ⊗ (regularAction C C).obj Y ≅
      (regularAction C C).obj (X ⊗ Y) := by
  let e : ((actionRightModuleFunctor (C := C) X).comp (actionRightModuleFunctor Y)).toFunctor ≅
      (actionRightModuleFunctor (C := C) (X ⊗ Y)).toFunctor := Functor.Monoidal.μIso (tensoringRight C) X Y
  have h : IsModuleNatTrans C
      (F := ((actionRightModuleFunctor (C := C) X).comp (actionRightModuleFunctor Y)).toFunctor)
      (G := (actionRightModuleFunctor (C := C) (X ⊗ Y)).toFunctor) e.hom := by
    intro Z m
    change ((α_ Z (m ⊗ X) Y).inv ≫ (α_ Z m X).inv ▷ Y) ≫ (α_ (Z ⊗ m) X Y).hom =
      Z ◁ (α_ m X Y).hom ≫ (α_ Z m (X ⊗ Y)).inv
    monoidal
  exact isoMk e h (h.inv e)

instance : (regularAction C C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := regularActionUnitIso C
    μIso := regularActionTensorIso C
    μIso_hom_natural_left := by
      intro X Y f Z
      apply Hom.ext
      exact μ_natural_left (tensoringRight C) f Z
    μIso_hom_natural_right := by
      intro X Y Z f
      apply Hom.ext
      exact μ_natural_right (tensoringRight C) Z f
    associativity := by
      intro X Y Z
      apply Hom.ext
      exact associativity (tensoringRight C) X Y Z
    left_unitality := by
      intro X
      apply Hom.ext
      exact left_unitality (tensoringRight C) X
    right_unitality := by
      intro X
      apply Hom.ext
      exact right_unitality (tensoringRight C) X }

/-- A dual pair of regular module endofunctors gives a dual pair
`P(𝟙), Q(𝟙)` in the original category. -/
@[instance_reducible] def exactPairingAtUnit {C : Type*} [Category* C] [MonoidalCategory C]
    (P Q : ModuleFunctor C C C) [ExactPairing P Q] :
    ExactPairing (P.toFunctor.obj (𝟙_ C)) (Q.toFunctor.obj (𝟙_ C)) := by
  let : (regularAction C C).Full := (regularEquivalence C C).fullyFaithfulInverse.full
  let : (regularAction C C).Faithful := (regularEquivalence C C).fullyFaithfulInverse.faithful
  letI : ExactPairing ((regularAction C C).obj (P.toFunctor.obj (𝟙_ C)))
      ((regularAction C C).obj (Q.toFunctor.obj (𝟙_ C))) :=
    exactPairingCongr (regularComparison P) (regularComparison Q)
  exact ExactPairing.ofFullyFaithful (regularAction C C) _ _

end CatLib.ModuleFunctor
