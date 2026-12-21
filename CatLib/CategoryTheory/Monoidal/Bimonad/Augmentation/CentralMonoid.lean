/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:02:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Crossing
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Multiplication and the lax half-braiding -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal MonadAlgebras
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsBimonad T]
set_option maxHeartbeats 650000
namespace Regular
variable (a : Regular T)
local notation "A" => T.free.obj (𝟙_ C)
local notation "H" => T.obj (𝟙_ C)
local notation "ι" => T.η.app (𝟙_ C)
local notation "F" => a.toAugmentation.trivial

def m : H ⊗ H ⟶ H := a.product.f

@[reassoc] theorem one_m : ι ▷ H ≫ a.m = (λ_ H).hom := a.one_product

theorem ext_pair {X Y : C} {N : T.Algebra}
    {f g : (A ⊗ F X) ⊗ F Y ⟶ N}
    (h : ι ▷ X ▷ Y ≫ f.f = ι ▷ X ▷ Y ≫ g.f) : f = g := by
  apply (cancel_epi (A ◁ (a.pair X Y).hom ≫ (α_ A (F X) (F Y)).inv)).mp
  rw [assoc,assoc]
  apply a.ext
  change ι ▷ (X ⊗ Y) ≫ H ◁ 𝟙 (X ⊗ Y) ≫ (α_ H X Y).inv ≫ f.f =
    ι ▷ (X ⊗ Y) ≫ H ◁ 𝟙 (X ⊗ Y) ≫ (α_ H X Y).inv ≫ g.f
  erw [whiskerLeft_id,id_comp,associator_inv_naturality_left_assoc,
    id_comp,associator_inv_naturality_left_assoc,h]

theorem m_one : H ◁ ι ≫ a.m = (ρ_ H).hom := by
  suffices h : A ◁ a.map ι ≫ a.product = A ◁ a.unitIso.hom ≫ (ρ_ A).hom by
    have t := congrArg Monad.Algebra.Hom.f h
    change H ◁ ι ≫ a.m = H ◁ 𝟙 (𝟙_ C) ≫ (ρ_ H).hom at t
    simpa using t
  apply a.ext
  change ι ▷ (𝟙_ C) ≫ H ◁ ι ≫ a.m = ι ▷ (𝟙_ C) ≫ H ◁ 𝟙 (𝟙_ C) ≫ (ρ_ H).hom
  erw [← whisker_exchange_assoc,a.one_m,whiskerLeft_id,id_comp,
    leftUnitor_naturality,rightUnitor_naturality,unitors_equal]
  rfl

theorem m_assoc : a.m ▷ H ≫ a.m = (α_ H H H).hom ≫ H ◁ a.m ≫ a.m := by
  suffices h : a.product ▷ F H ≫ a.product = (α_ A (F H) (F H)).hom ≫
      A ◁ ((a.pair H H).inv ≫ a.map a.m) ≫ a.product by
    have t := congrArg Monad.Algebra.Hom.f h
    change a.m ▷ H ≫ a.m = (α_ H H H).hom ≫ H ◁ (𝟙 _ ≫ a.m) ≫ a.m at t
    simpa only [id_comp] using t
  apply a.ext_pair
  change ι ▷ H ▷ H ≫ a.m ▷ H ≫ a.m =
    ι ▷ H ▷ H ≫ (α_ H H H).hom ≫ H ◁ (𝟙 _ ≫ a.m) ≫ a.m
  erw [id_comp,← comp_whiskerRight_assoc,a.one_m,associator_naturality_left_assoc,
    ← whisker_exchange_assoc,a.one_m,leftUnitor_naturality]
  monoidal

@[instance_reducible] def mon : MonObj H where
  one := ι
  mul := a.m
  one_mul := a.one_m
  mul_one := a.m_one
  mul_assoc := a.m_assoc

theorem m_cross (X : C) :
    a.m ▷ X ≫ a.s X = (α_ H H X).hom ≫ H ◁ a.s X ≫ (α_ H X H).inv ≫
      a.s X ▷ H ≫ (α_ X H H).hom ≫ X ◁ a.m := by
  let r := (a.pair H X).inv ≫ a.map (a.s X) ≫ (a.pair X H).hom
  suffices h : a.product ▷ F X ≫ a.σ X = (α_ A (F H) (F X)).hom ≫ A ◁ r ≫
      (α_ _ _ _).inv ≫ a.σ X ▷ F H ≫ (α_ _ _ _).hom ≫ F X ◁ a.product by
    have t := congrArg Monad.Algebra.Hom.f h
    change a.m ▷ X ≫ a.s X = (α_ H H X).hom ≫ H ◁ (𝟙 _ ≫ a.s X ≫ 𝟙 _) ≫ (α_ H X H).inv ≫
      a.s X ▷ H ≫ (α_ X H H).hom ≫ X ◁ a.m at t
    simpa only [id_comp,comp_id] using t
  apply a.ext_pair
  change ι ▷ H ▷ X ≫ a.m ▷ X ≫ a.s X =
    ι ▷ H ▷ X ≫ (α_ H H X).hom ≫ H ◁ (𝟙 _ ≫ a.s X ≫ 𝟙 _) ≫ (α_ H X H).inv ≫
      a.s X ▷ H ≫ (α_ X H H).hom ≫ X ◁ a.m
  erw [id_comp,comp_id,← comp_whiskerRight_assoc,a.one_m,associator_naturality_left_assoc,
    ← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc,a.s_one,comp_whiskerRight,comp_whiskerRight,assoc,assoc,
    associator_naturality_middle_assoc,← whiskerLeft_comp,a.one_m]
  monoidal

end Regular
end CatLib.Bimonad
