/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:51:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.PostcompositionAction

/-! # Exactness of the postcomposition action (EGNO 7.12.14)

For fixed `H : N ⥤ M` the action in the dual variable is precomposition
with `H`. Its right adjoint is again precomposition and so preserves
epimorphisms. Hence the action takes projectives to projectives.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace RightExactModuleFunctor

variable {k : Type*} [Field k] {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    (P : Type*) [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    (F : RightExactModuleFunctor C N M k)

instance precompose_linear [∀ X : C, (actionLeft P X).Additive]
    [∀ X : C, (actionLeft P X).Linear k] : (precompose P F).Linear k where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    rfl

instance postcompose_additive [∀ X : C, (actionLeft N X).Additive]
    [∀ X : C, (actionLeft M X).Additive] : (postcompose P F).Additive where
  map_add {_ _} f g := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext p
    let : F.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ F.obj.toFunctor F.property.1
    exact F.obj.toFunctor.map_add (f := f.hom.hom.app p) (g := g.hom.hom.app p)

instance postcompose_linear [∀ X : C, (actionLeft N X).Additive]
    [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft N X).Linear k]
    [∀ X : C, (actionLeft M X).Linear k] : (postcompose P F).Linear k where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext p
    let : F.obj.toFunctor.Linear k := F.property.2
    exact F.obj.toFunctor.map_smul r (f.hom.hom.app p)

end RightExactModuleFunctor

namespace DualModuleCategory

open RightExactModuleFunctor

variable (k : Type*) [Field k]

section Exact
variable {C M N : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [EnoughProjectives C]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

/-- EGNO 7.12.14. Projective endofunctors take arbitrary module functors
to projective module functors by postcomposition. -/
theorem postcompositionExact (exactN : IsExactModuleAction C N) (exactM : IsExactModuleAction C M) :
    IsExactModuleAction (DualModuleCategory C M k) (RightExactModuleFunctor C N M k) := by
  intro F hF H
  exact precompose_projective k exactN exactM H F.unmop
    (((unmopEquiv _).map_projective_iff F).mpr hF)

end Exact

universe u v w z

variable {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {N : Type w} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {M : Type z} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

local notation "D" => DualModuleCategory C M k
local notation "R" => RightExactModuleFunctor C N M k

/-- With the finite structures of §§7.11–7.12, postcomposition is a
linear module action, including exactness in the acting variable. -/
theorem postcompositionLinearModuleCategory (exactN : IsExactModuleAction C N)
    (exactM : IsExactModuleAction C M) :
    letI := finiteMultitensorOfExact k exactM
    letI := RightExactModuleFunctor.abelian k C N M
    LinearModuleCategory D R k := by
  let := finiteMultitensorOfExact k exactM
  let := RightExactModuleFunctor.abelian k C N M
  let := RightExactModuleFunctor.finiteAbelian k C N M
  exact {
    additive_left F := inferInstanceAs (postcompose N F.unmop).Additive
    linear_left F := inferInstanceAs ((postcompose N F.unmop).Linear k)
    linear_right H := inferInstanceAs ((unmopFunctor _ ⋙ precompose M H).Linear k)
    leftExact_right H := by
      let := (precompose_exact M H exactN exactM).1
      exact inferInstanceAs (PreservesFiniteLimits ((unmopEquiv _).functor ⋙ precompose M H))
    rightExact_right H := by
      let := (precompose_exact M H exactN exactM).2
      exact inferInstanceAs (PreservesFiniteColimits ((unmopEquiv _).functor ⋙ precompose M H)) }

end DualModuleCategory
end CatLib
