/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:46:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedRightExact
public import CatLib.TensorCategory.Module.DualLinear
public import CatLib.CategoryTheory.Monoidal.RelativeCenterLinear
public import CatLib.TensorCategory.Module.BimoduleCategory
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Finite bimodule categories

A commuting pair of linear module structures on a finite abelian
category. The right action is read as a left action for the reversed
tensor. By rigidity, separately right exact bilinear actions suffice.
See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] monoidalOppositeLeftAction FiniteMultitensorCategory.reverseTensor
  endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k] (C D : Type*) [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]

/-- A finite bimodule category over two finite multitensor categories. -/
structure FiniteBimoduleCategory where
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [finiteAbelian : FiniteAbelianCategory k carrier]
  [leftAction : MonoidalLeftAction C carrier]
  [rightAction : MonoidalRightAction D carrier]
  [bimodule : BimoduleCategory C D carrier]
  [leftModule : LinearModuleCategory C carrier k]
  [rightModule : LinearModuleCategory Dᴹᵒᵖ carrier k]

namespace FiniteBimoduleCategory
attribute [instance] category abelian linear finiteAbelian leftAction rightAction bimodule
  leftModule rightModule

/-- Assemble the two linear module structures from right exact actions. -/
def ofRightExact (P : Type u) [Category.{v} P] [Abelian P] [Linear k P] [FiniteAbelianCategory k P]
    [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P]
    (l : ∀ p : P, rightExactLinear k C P (actionRight C p))
    (r : ∀ p : P, rightExactLinear k D P (MonoidalRightAction.actionLeft D p))
    (L : ∀ X : C, rightExactLinear k P P (actionLeft P X))
    (R : ∀ Y : D, rightExactLinear k P P (MonoidalRightAction.actionRight P Y)) :
    FiniteBimoduleCategory k C D := by
  let (p : P) : PreservesFiniteColimits (actionRight C p) := (l p).1
  let (p : P) : (actionRight C p).Linear k := (l p).2
  let (X : C) : (actionLeft P X).Linear k := (L X).2
  let (p : P) : PreservesFiniteColimits (MonoidalRightAction.actionLeft D p) := (r p).1
  let (p : P) : (MonoidalRightAction.actionLeft D p).Linear k := (r p).2
  let (p : P) : PreservesFiniteColimits (actionRight Dᴹᵒᵖ p) :=
    comp_preservesFiniteColimits (unmopEquiv D).functor (MonoidalRightAction.actionLeft D p)
  let (p : P) : (actionRight Dᴹᵒᵖ p).Linear k :=
    inferInstanceAs ((unmopFunctor D ⋙ MonoidalRightAction.actionLeft D p).Linear k)
  let (Y : Dᴹᵒᵖ) : (actionLeft P Y).Linear k := (R Y.unmop).2
  exact { carrier := P
          leftModule := LinearModuleCategory.ofRightExact C P k
          rightModule := LinearModuleCategory.ofRightExact Dᴹᵒᵖ P k }

/-- The regular bimodule of a finite multitensor category. -/
def regular : FiniteBimoduleCategory k C C :=
  ofRightExact k C C C
    (fun X => ⟨inferInstanceAs (PreservesFiniteColimits (tensorRight X)), inferInstanceAs ((tensorRight X).Linear k)⟩)
    (fun X => ⟨inferInstanceAs (PreservesFiniteColimits (tensorLeft X)), inferInstanceAs ((tensorLeft X).Linear k)⟩)
    (fun X => ⟨inferInstanceAs (PreservesFiniteColimits (tensorLeft X)), inferInstanceAs ((tensorLeft X).Linear k)⟩)
    (fun X => ⟨inferInstanceAs (PreservesFiniteColimits (tensorRight X)), inferInstanceAs ((tensorRight X).Linear k)⟩)

variable {k C D} (M : FiniteBimoduleCategory.{u,v} k C D)

theorem leftAt (m : M.carrier) : rightExactLinear k C M.carrier (actionRight C m) :=
  ⟨LinearModuleCategory.rightExact_right (k := k) m, inferInstance⟩

theorem leftBy (X : C) : rightExactLinear k M.carrier M.carrier (actionLeft M.carrier X) :=
  ⟨(actionLeft_exact X).2, inferInstance⟩

theorem rightAt (m : M.carrier) :
    rightExactLinear k D M.carrier (MonoidalRightAction.actionLeft D m) :=
  ⟨comp_preservesFiniteColimits (mopEquiv D).functor (actionRight Dᴹᵒᵖ m),
    inferInstanceAs ((mopFunctor D ⋙ actionRight Dᴹᵒᵖ m).Linear k)⟩

theorem rightBy (Y : D) :
    rightExactLinear k M.carrier M.carrier (MonoidalRightAction.actionRight M.carrier Y) :=
  ⟨(actionLeft_exact (mop Y)).2, inferInstanceAs ((actionLeft M.carrier (mop Y)).Linear k)⟩

/-- Right translations as right exact endofunctors of the left module. -/
def exactTranslations : D ⥤ RightExactModuleFunctor C M.carrier M.carrier k :=
  (rightExactModuleFunctor C M.carrier M.carrier k).lift M.bimodule.rightTranslations M.rightBy

instance : M.exactTranslations.Monoidal :=
  monoidalLift (rightExactModuleFunctor C M.carrier M.carrier k) M.bimodule.rightTranslations M.rightBy

instance rightAdditive (Y : D) : (MonoidalRightAction.actionRight M.carrier Y).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (M.rightBy Y).1

instance rightLinear (Y : D) : (MonoidalRightAction.actionRight M.carrier Y).Linear k :=
  (M.rightBy Y).2

instance rightPreservesFiniteColimits (Y : D) :
    PreservesFiniteColimits (MonoidalRightAction.actionRight M.carrier Y) := (M.rightBy Y).1

instance leftPreservesFiniteColimits (X : C) :
    PreservesFiniteColimits (MonoidalLeftAction.actionLeft M.carrier X) := (M.leftBy X).1

/-- Right translations are linear and preserve finite colimits. -/
def rightActionDual : Dᴹᵒᵖ ⥤ DualModuleCategory C M.carrier k := reversedFunctor M.exactTranslations

instance : M.rightActionDual.Monoidal := inferInstanceAs (reversedFunctor M.exactTranslations).Monoidal

instance : M.rightActionDual.Additive where
  map_add {X Y f g} := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let F := actionRight Dᴹᵒᵖ m
    let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (LinearModuleCategory.rightExact_right (k := k) m)
    exact F.map_add (f := f) (g := g)

instance : M.rightActionDual.Linear k where
  map_smul {X Y} f r := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact (actionRight Dᴹᵒᵖ m).map_smul r f

/-- The relative-center model of the category of right exact bimodule
endofunctors under functional composition. -/
abbrev endCat := RelativeCenter M.rightActionDual

end FiniteBimoduleCategory
end CatLib
