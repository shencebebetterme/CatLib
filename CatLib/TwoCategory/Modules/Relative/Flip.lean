/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:38:06 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Translations
public import CatLib.TensorCategory.Module.RelativeDeligneFlip
public import CatLib.TensorCategory.Module.RightLinearOpposite
public import CatLib.TensorCategory.Module.InvertibleBimoduleCategory

/-! # Reversing the order of bimodule tensor products

Exchange the two exterior actions, invert the middle balancing and
reverse the tensor orders of all three acting categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v

/-- View a left linear functor as right linear over the reversed tensor category. -/
@[instance_reducible] def ModuleFunctor.flipLeftLinear (C : Type*) [Category* C] [MonoidalCategory C]
    {M P : Type*} [Category* M] [Category* P] [MonoidalLeftAction C M] [MonoidalLeftAction C P]
    (F : M ⥤ P) [F.LeftLinear C] : F.RightLinear Cᴹᵒᵖ where
  μᵣ m x := μₗ F x.unmop m
  δᵣ m x := δₗ F x.unmop m
  μᵣ_naturality_left f x := μₗ_naturality_right F x.unmop f
  μᵣ_naturality_right m {_ _} f := μₗ_naturality_left F f.unmop m
  μᵣ_associativity m x y := μₗ_associativity F y.unmop x.unmop m
  μᵣ_unitality m := μₗ_unitality (C := C) F m
  δᵣ_naturality_left f x := δₗ_naturality_right F x.unmop f
  δᵣ_naturality_right m {_ _} f := δₗ_naturality_left F f.unmop m
  δᵣ_associativity m x y := δₗ_associativity F y.unmop x.unmop m
  δᵣ_unitality_inv m := δₗ_unitality_inv (C := C) F m
  μᵣ_comp_δᵣ m x := μₗ_comp_δₗ F x.unmop m
  δᵣ_comp_μᵣ m x := δₗ_comp_μₗ F x.unmop m

namespace BimoduleFlip

/-- Local instance for working with reversed bimodule products. -/
scoped instance flipped
    {C D M : Type*} [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [b : BimoduleCategory C D M] : BimoduleCategory Dᴹᵒᵖ Cᴹᵒᵖ M := b.flip

end BimoduleFlip
open scoped BimoduleFlip
variable {C D E M N P : Type*}
    [Category* C] [Category* D] [Category* E] [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    {B : BalancedBifunctor D M N P} (b : B.OuterActions C E)

local notation "R" => MonoidalRightAction.actionRight

/-- The two outer lineators are exchanged when the inputs are exchanged. -/
def BalancedBifunctor.OuterActions.flip : B.flip.OuterActions Eᴹᵒᵖ Cᴹᵒᵖ where
  leftLinear m := by
    letI := b.rightLinear m
    exact (ModuleFunctor.ofRightLinear E (B.second m)).linear
  rightLinear n := by
    letI := b.leftLinear n
    exact ModuleFunctor.flipLeftLinear C (B.first n)
  left_naturality Y n _ _ f := b.right_naturality f n Y.unmop
  right_naturality f m X := b.left_naturality X.unmop m f
  interchange Y n m X := by
    let (m : M) := b.rightLinear m
    let (n : N) := b.leftLinear n
    let x := X.unmop
    let y := Y.unmop
    change δₗ (R P y) x (B.toFunctor.obj (m,n)) ≫ x ⊴ₗ μᵣ (B.second m) n y ≫
      μₗ (B.first (n ⊙ᵣ y)) x m =
      μₗ (B.first n) x m ⊵ᵣ y ≫ μᵣ (B.second (x ⊙ₗ m)) n y
    rw [← b.interchange, δₗ_comp_μₗ_assoc]
  balance_left Y n d m := by
    let (m : M) := b.rightLinear m
    let x := d.unmop
    let y := Y.unmop
    change μᵣ (B.second m) (x ⊙ₗ n) y ≫ (B.second m).map (δₗ (R N y) x n) ≫
      (B.balance m x (n ⊙ᵣ y)).inv =
      (B.balance m x n).inv ⊵ᵣ y ≫ μᵣ (B.second (m ⊙ᵣ x)) n y
    apply (cancel_epi ((B.balance m x n).hom ⊵ᵣ y)).mp
    rw [← Category.assoc, ← b.balance_right, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc, μₗ_comp_δₗ]
    erw [(B.second m).map_id, Category.id_comp, Iso.hom_inv_id,
      Category.comp_id, ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  balance_right n d m X := by
    let (n : N) := b.leftLinear n
    let x := X.unmop
    let y := d.unmop
    change μₗ (B.first (y ⊙ₗ n)) x m ≫ (B.balance (x ⊙ₗ m) y n).inv ≫
      (B.first n).map (δₗ (R M y) x m) =
      x ⊴ₗ (B.balance m y n).inv ≫ μₗ (B.first n) x (m ⊙ᵣ y)
    apply (cancel_epi (x ⊴ₗ (B.balance m y n).hom)).mp
    rw [← Category.assoc, ← b.balance_left, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, ← Functor.map_comp, μₗ_comp_δₗ]
    erw [(B.first n).map_id, Category.comp_id,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp]

variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P]
    [Linear k M] [Linear k N] [Linear k P]

/-- The reversed bimodule product represents balanced functors in the opposite order. -/
def BimoduleTensorProduct.flip (T : BimoduleTensorProduct.{v,u} k C D E M N P) :
    BimoduleTensorProduct.{v,u} k Eᴹᵒᵖ Dᴹᵒᵖ Cᴹᵒᵖ N M P where
  toRelativeDeligneTensorProduct := T.toRelativeDeligneTensorProduct.flip
  outer := T.outer.flip

end CatLib
