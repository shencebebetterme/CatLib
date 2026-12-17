/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:33:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneLeftUnit
public import CatLib.TensorCategory.Module.RightLinearOpposite
public import CatLib.TwoCategory.Modules.Relative.Translations

/-! # The left unit as an equivariant relative Deligne product

The left regular product uses the associator on the first variable and
the inverse bimodule interchange on the second variable.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear Functor.LaxRightLinear
open scoped MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

namespace BimoduleTensorProduct
variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]

local notation "T" => BalancedBifunctor.leftAction C M
local notation "R" => MonoidalRightAction.actionRight M

private theorem leftFirst_map {X Y : C} (f : X ⟶ Y) (m : M) :
    ((T).first m).map f = f ⊵ₗ m := actionHom_id f m
private theorem leftSecond_map (X : C) {m n : M} (f : m ⟶ n) :
    ((T).second X).map f = X ⊴ₗ f := id_actionHom X f

/-- The associator makes evaluation of the left action at `m` a left module functor. -/
@[instance_reducible] def leftUnitFirst (m : M) : ((T).first m).LeftLinear C := by
  let F := actionRight C m
  letI : F.LeftLinear C := (actionRightModuleFunctor (C := C) m).linear
  letI : ((T).first m).LaxLeftLinear C := {
    μₗ := μₗ F
    μₗ_naturality_left := by intro X Y f x; rw [leftFirst_map]; exact μₗ_naturality_left F f x
    μₗ_naturality_right := by intro X x y f; simp only [leftFirst_map]; exact μₗ_naturality_right F X f
    μₗ_associativity := by intro X Y x; rw [leftFirst_map]; exact μₗ_associativity F X Y x
    μₗ_unitality := by intro x; rw [leftFirst_map]; exact μₗ_unitality F x }
  letI (X Y : C) : IsIso (μₗ ((T).first m) X Y) := inferInstanceAs (IsIso (μₗ F X Y))
  exact ModuleInternalHom.leftLinearOfIsIso _

variable [MonoidalRightAction D M] [b : BimoduleCategory C D M]

/-- The inverse interchange makes left translation by `X` a right module functor. -/
@[instance_reducible] def leftUnitSecond (X : C) : ((T).second X).RightLinear D := by
  let F := actionLeft M X
  letI : F.LeftLinear Dᴹᵒᵖ := b.flipTranslation X
  letI : ((T).second X).LaxLeftLinear Dᴹᵒᵖ := {
    μₗ := μₗ F
    μₗ_naturality_left := by intro Y Z f m; rw [leftSecond_map]; exact μₗ_naturality_left F f m
    μₗ_naturality_right := by intro Y m n f; simp only [leftSecond_map]; exact μₗ_naturality_right F Y f
    μₗ_associativity := by intro Y Z m; rw [leftSecond_map]; exact μₗ_associativity F Y Z m
    μₗ_unitality := by intro m; rw [leftSecond_map]; exact μₗ_unitality F m }
  letI (Y : Dᴹᵒᵖ) (m : M) : IsIso (μₗ ((T).second X) Y m) := inferInstanceAs (IsIso (μₗ F Y m))
  exact ModuleFunctor.toRightLinear (D := D)
    {toFunctor := (T).second X, linear := ModuleInternalHom.leftLinearOfIsIso _}

/-- The left regular balancing respects the two outer actions. -/
def regularLeftOuter : (T).OuterActions C D where
  leftLinear := leftUnitFirst
  rightLinear := leftUnitSecond
  left_naturality X Y {m n} f := by
    simp only [leftSecond_map]
    change X ⊴ₗ Y ⊴ₗ f ≫ (αₗ X Y n).inv = (αₗ X Y m).inv ≫ (X ⊗ Y) ⊴ₗ f
    simpa only [id_actionHom, id_tensorHom_id] using actionAssocIso_inv_naturality (𝟙 X) (𝟙 Y) f
  right_naturality f m Y := by
    simp only [leftFirst_map]
    exact δₗ_naturality_left (R Y) f m
  interchange X Y m Z := by
    change μₗ (R Z) X (Y ⊙ₗ m) ≫ (R Z).map (αₗ X Y m).inv ≫ δₗ (R Z) (X ⊗ Y) m =
      X ⊴ₗ δₗ (R Z) Y m ≫ (αₗ X Y ((R Z).obj m)).inv
    rw [← δₗ_associativity_inv, μₗ_comp_δₗ_assoc]
  balance_left X Y Z m := by
    rw [leftFirst_map]
    change (αₗ X (Y ⊗ Z) m).inv ≫ (α_ X Y Z).inv ⊵ₗ m ≫ (αₗ (X ⊗ Y) Z m).hom =
      X ⊴ₗ (αₗ Y Z m).hom ≫ (αₗ X Y (Z ⊙ₗ m)).inv
    apply (cancel_epi (αₗ X (Y ⊗ Z) m).hom).mp
    apply (cancel_mono (αₗ X Y (Z ⊙ₗ m)).hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    have h := (T).associativity X Y Z m
    change ((α_ X Y Z).inv ⊙ₗₘ 𝟙 m) ≫ (αₗ (X ⊗ Y) Z m).hom ≫ (αₗ X Y (Z ⊙ₗ m)).hom =
      (αₗ X (Y ⊗ Z) m).hom ≫ (𝟙 X ⊙ₗₘ (αₗ Y Z m).hom) at h
    rwa [actionHom_id, id_actionHom] at h
  balance_right X Y m Z := by
    rw [leftSecond_map]
    change δₗ (R Z) (X ⊗ Y) m ≫ (αₗ X Y ((R Z).obj m)).hom ≫ X ⊴ₗ μₗ (R Z) Y m =
      (R Z).map (αₗ X Y m).hom ≫ δₗ (R Z) X (Y ⊙ₗ m)
    rw [δₗ_associativity_assoc, ← actionHomRight_comp, δₗ_comp_μₗ, actionHomRight_id, Category.comp_id]

variable (k : Type*) [Field k] [Abelian C] [Abelian M] [Linear k C] [Linear k M]

/-- The left action realizes the bimodule unit product `C ⊠_C M ≃ M`. -/
def regularLeft (h : rightExactBilinear k C M M (T).toFunctor) :
    BimoduleTensorProduct k C C D C M M where
  toRelativeDeligneTensorProduct := RelativeDeligneTensorProduct.regularLeft k C M h
  outer := regularLeftOuter

end BimoduleTensorProduct

namespace FiniteSemisimpleBimoduleCategory
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)

/-- The given bimodule realizes the product with a regular left factor,
including the two outer actions. -/
def regularLeftProduct : BimoduleTensorProduct k C C D C M.carrier M.carrier :=
  BimoduleTensorProduct.regularLeft k
    (BalancedBifunctor.rightExact_leftAction C M.carrier k M.leftAt M.leftBy)

end FiniteSemisimpleBimoduleCategory
end CatLib
