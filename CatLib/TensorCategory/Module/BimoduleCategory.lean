/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:07:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularDual
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Commuting actions on bimodule categories

A `(C,D)`-bimodule category has left and right actions with a coherent
interchange `X · (m · Y) ≅ (X · m) · Y`. Equivalently, right translations
are left module functors and the right action constraints are module
transformations. See EGNO, *Tensor Categories*, §7.1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
variable (C D M : Type*) [Category* C] [Category* D] [Category* M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]

/-- Compatibility of existing left and right actions. The isomorphism
`X · (m · Y) ≅ (X · m) · Y` is the lineator of right translation by `Y`.
The right unitor and right associator are equivariant for these lineators. -/
class BimoduleCategory [MonoidalRightAction D M] where
  /-- Each `m ↦ m · Y` is a left module functor. -/
  [translation (Y : D) : (MonoidalRightAction.actionRight M Y).LeftLinear C]
  /-- Maps of right-acting objects induce module transformations. -/
  naturality {Y Z : D} (g : Y ⟶ Z) : IsModuleNatTrans C ((MonoidalRightAction.curriedAction D M).map g)
  /-- Moving `X` across consecutive right translations agrees with moving it across `Y ⊗ Z`. -/
  tensor (X : C) (m : M) (Y Z : D) :
    μₗ (MonoidalRightAction.actionRight M Z) X (m ⊙ᵣ Y) ≫
      μₗ (MonoidalRightAction.actionRight M Y) X m ⊵ᵣ Z ≫ (αᵣ (X ⊙ₗ m) Y Z).inv =
      X ⊴ₗ (αᵣ m Y Z).inv ≫ μₗ (MonoidalRightAction.actionRight M (Y ⊗ Z)) X m
  /-- Moving the left action across the right unit commutes with `ρᵣ`. -/
  unit (X : C) (m : M) :
    μₗ (MonoidalRightAction.actionRight M (𝟙_ D)) X m ≫ (ρᵣ[D] (X ⊙ₗ m)).hom =
      X ⊴ₗ (ρᵣ[D] m).hom

attribute [instance] BimoduleCategory.translation

namespace BimoduleCategory
variable {C D M}

/-- The regular bimodule category `{}_C C_C` has the inverse associator
`X ⊗ (m ⊗ Y) ≅ (X ⊗ m) ⊗ Y` as its interchange. -/
instance regular : BimoduleCategory C C C where
  translation Y := (actionRightModuleFunctor (C := C) Y).linear
  naturality g := ((ModuleFunctor.regularAction C C).map g).comm
  tensor X m Y Z := by
    change (α_ X (m ⊗ Y) Z).inv ≫ (α_ X m Y).inv ▷ Z ≫ (α_ (X ⊗ m) Y Z).hom =
      X ◁ (α_ m Y Z).hom ≫ (α_ X m (Y ⊗ Z)).inv
    monoidal
  unit X m := by change (α_ X m _).inv ≫ (ρ_ _).hom = X ◁ (ρ_ m).hom; monoidal

variable [MonoidalRightAction D M] (b : BimoduleCategory C D M)

/-- Right translation as a functor into left module endofunctors. -/
def rightTranslations : D ⥤ ModuleFunctor C M M where
  obj Y := {toFunctor := MonoidalRightAction.actionRight M Y, linear := b.translation Y}
  map f := ⟨_, b.naturality f⟩
  map_id X := ModuleFunctor.Hom.ext ((MonoidalRightAction.curriedAction D M).map_id X)
  map_comp f g := ModuleFunctor.Hom.ext ((MonoidalRightAction.curriedAction D M).map_comp f g)

attribute [local instance] endofunctorMonoidalCategory
/-- The right action tensorator `R_Z ∘ R_Y ≅ R_{Y⊗Z}` is a module isomorphism. -/
instance : b.rightTranslations.Monoidal := by
  let R := MonoidalRightAction.curriedAction D M
  let T := b.rightTranslations
  let ε := Functor.Monoidal.εIso R
  let μ := Functor.Monoidal.μIso R
  have unit : IsModuleNatTrans C (F := (ModuleFunctor.id C M).toFunctor)
      (G := (T.obj (𝟙_ D)).toFunctor) ε.hom := by
    intro X m
    change 𝟙 _ ≫ (ρᵣ[D] _).inv = X ⊴ₗ (ρᵣ[D] m).inv ≫ _
    rw [Category.id_comp]
    apply (cancel_mono (ρᵣ[D] (X ⊙ₗ m)).hom).mp
    erw [Category.assoc, b.unit, Iso.inv_hom_id, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id]
  have tensor (Y Z : D) : IsModuleNatTrans C (F := ((T.obj Y).comp (T.obj Z)).toFunctor)
      (G := (T.obj (Y ⊗ Z)).toFunctor) (μ Y Z).hom := by
    intro X m
    exact (Category.assoc _ _ _).trans (b.tensor X m Y Z)
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := ModuleFunctor.isoMk ε unit (IsModuleNatTrans.inv (C := C)
      (F := (ModuleFunctor.id C M).toFunctor) (G := (T.obj (𝟙_ D)).toFunctor) ε unit)
    μIso := fun Y Z => ModuleFunctor.isoMk (μ Y Z) (tensor Y Z) (IsModuleNatTrans.inv (C := C)
      (F := ((T.obj Y).comp (T.obj Z)).toFunctor) (G := (T.obj (Y ⊗ Z)).toFunctor) (μ Y Z) (tensor Y Z))
    μIso_hom_natural_left := fun f Y => ModuleFunctor.Hom.ext (Functor.LaxMonoidal.μ_natural_left R f Y)
    μIso_hom_natural_right := fun X f => ModuleFunctor.Hom.ext (Functor.LaxMonoidal.μ_natural_right R X f)
    associativity := fun X Y Z => ModuleFunctor.Hom.ext (Functor.LaxMonoidal.associativity R X Y Z)
    left_unitality := fun X => ModuleFunctor.Hom.ext (Functor.LaxMonoidal.left_unitality R X)
    right_unitality := fun X => ModuleFunctor.Hom.ext (Functor.LaxMonoidal.right_unitality R X) }

section FromTranslations
variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
attribute [local instance] endofunctorMonoidalCategory

variable (F : D ⥤ ModuleFunctor C M M) [F.Monoidal]

/-- A monoidal family of left module functors gives the right action
`m · Y = F(Y)(m)`. -/
@[instance_reducible] def rightAction : MonoidalRightAction D M :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (F ⋙ ModuleFunctor.forget)

/-- The right action of a monoidal family commutes with the given left action.
Its interchange is the lineator of `F(Y)`. -/
@[instance_reducible] def ofTranslations :
    letI := rightAction F
    BimoduleCategory C D M := by
  letI := rightAction F
  exact {
    translation Y := (F.obj Y).linear
    naturality g := (F.map g).comm
    tensor X m Y Z := by
      let t := Functor.LaxMonoidal.μ F Y Z
      have w := t.comm X m
      change (_ ≫ _) ≫ t.hom.app _ = X ⊴ₗ t.hom.app m ≫ _ at w
      change _ ≫ _ ≫ (𝟙 _ ≫ t.hom.app _) = X ⊴ₗ (𝟙 _ ≫ t.hom.app m) ≫ _
      rw [Category.id_comp, Category.id_comp]
      exact (Category.assoc _ _ _).symm.trans w
    unit X m := by
      let t := Functor.OplaxMonoidal.η F
      have w := t.comm X m
      change _ ≫ t.hom.app _ = X ⊴ₗ t.hom.app m ≫ 𝟙 _ at w
      change _ ≫ (t.hom.app _ ≫ 𝟙 _) = X ⊴ₗ (t.hom.app m ≫ 𝟙 _)
      rw [Category.comp_id, Category.comp_id]
      rw [Category.comp_id] at w
      exact w }

end FromTranslations

end BimoduleCategory

namespace MoritaDualEquivalence
variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
  {k : Type*} [Field k] [Abelian C] [Abelian D] [Abelian M] [Linear k C] [Linear k D] [Linear k M]
  (e : MoritaDualEquivalence (C := C) (D := D) k M)

/-- The category on the right acts by all right-exact linear module endofunctors.
The tensor order is `R_{Y⊗Z} ≅ R_Z ∘ R_Y`. -/
abbrev translations : D ⥤ RightExactModuleFunctor C M M k := unreversedFunctor e.equiv.functor

/-- The right action on the Morita witness has `m · Y = e(Y)(m)`. -/
@[instance_reducible] def rightAction : MonoidalRightAction D M :=
  BimoduleCategory.rightAction (e.translations ⋙ (rightExactModuleFunctor C M M k).ι)

/-- A Morita comparison realizes its given module category as a `(C,D)`-bimodule
category. The interchange is supplied by the comparison endofunctors. -/
@[instance_reducible] def bimoduleCategory :
    letI := e.rightAction
    BimoduleCategory C D M :=
  BimoduleCategory.ofTranslations (e.translations ⋙ (rightExactModuleFunctor C M M k).ι)

end MoritaDualEquivalence

end CatLib
