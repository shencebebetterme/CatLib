/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:08:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaHom

/-! # The regular target of the Morita functor (EGNO 7.12.16)

The endofunctors of `M`, with the precomposition action of the reverse
dual `D`, are equivalent to the regular left `D`-module. Reversing tensor
order twice identifies precomposition with left multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

local notation "B" => RightExactModuleFunctor C M M k
local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ

/-- The module equivalence `Fun_C(M,M) ≌ D` has identity lineators. -/
def moritaRegularTarget : ModuleEquivalence D B D where
  toFunctor := (mopMopEquivalence B).inverse
  linear := by
    let F := (mopMopEquivalence B).inverse
    letI : F.LaxLeftLinear D := {
      μₗ _ _ := 𝟙 _
      μₗ_naturality_left := by
        intro X Y f H
        rw [Category.id_comp, Category.comp_id]
        rfl
      μₗ_naturality_right := by
        intro X H I f
        rw [Category.id_comp, Category.comp_id]
        rfl
      μₗ_associativity := by
        intro X Y H
        rw [Category.id_comp, actionHomRight_id, Category.id_comp]
        exact (Category.comp_id (αₗ X Y (F.obj H)).hom).symm
      μₗ_unitality := by
        intro H
        rw [Category.id_comp]
        rfl }
    letI (X : D) (H : B) : IsIso (μₗ F X H) := inferInstanceAs (IsIso (𝟙 (X ⊙ₗ F.obj H)))
    exact ModuleInternalHom.leftLinearOfIsIso F

instance moritaRegularTarget_linear [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).Linear k] : (moritaRegularTarget k C M).toFunctor.Linear k where
  map_smul _ _ := rfl

universe u v w
section
variable {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

/-- The same comparison in the right-exact linear functor category. -/
def moritaRegularTargetExact (h : IsExactModuleAction C M) :
    letI := reverseFiniteMultitensorOfExact k h
    letI := RightExactModuleFunctor.abelian k C M M
    RightExactModuleFunctor (DualModuleCategory C M k)ᴹᵒᵖ
      (RightExactModuleFunctor C M M k) (DualModuleCategory C M k)ᴹᵒᵖ k := by
  let := reverseFiniteMultitensorOfExact k h
  let := RightExactModuleFunctor.abelian k C M M
  exact ⟨(moritaRegularTarget k C M).toModuleFunctor,
    ModuleFunctor.equiv_rightExactLinear k (moritaRegularTarget k C M)⟩

end
end CatLib.DualModuleCategory
